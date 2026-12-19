pub mod ast;
mod ast_alias_subst;
pub mod ast_helpers;
pub mod ast_subst;
pub mod ast_visit;
pub mod builtins;
pub mod cache;
pub mod closure_mono;
pub mod comptime;
pub mod derive;
pub mod desugar;
pub mod fmt;
pub mod gpu_ir;
pub mod graph_calls;
pub mod hir;
pub mod ide_ast;
pub mod lang_inventory;
pub mod layout;
pub mod layout_niche;
pub mod lexer;
pub mod literate;
pub mod node_id;
pub mod parser;
pub mod prelude;
pub mod span;
pub mod virtual_std;

pub use ast::*;
pub use ast_helpers::{collect_call_sites_block, collect_call_sites_expr, expr_brief};
pub use ast_visit::{
    AstMutVisitor, AstVisitor, collect_all_idents_block, collect_all_idents_expr,
    collect_all_idents_pattern, collect_all_idents_stmt, collect_all_idents_type_expr,
    collect_free_idents_block, collect_free_idents_expr, collect_free_idents_stmt,
    collect_pattern_bound_vars, rename_idents_in_block, rename_idents_in_expr,
    rename_idents_in_stmt, strip_type_expr_spans, subst_block_map, subst_expr_map,
    subst_ident_in_expr, subst_ident_with_expr, subst_type_expr, type_expr_contains_any_name,
    walk_block, walk_block_mut, walk_expr, walk_expr_mut, walk_fn_decl, walk_fn_mut, walk_item,
    walk_item_mut, walk_pattern, walk_pattern_mut, walk_program, walk_program_mut, walk_stmt,
    walk_stmt_mut, walk_type_expr, walk_type_expr_mut,
};
pub use builtins::{
    BUILTIN_DECLS, BuiltinDecl, BuiltinId, BuiltinTier, TargetSupport, builtin_decl_by_id,
    builtin_tier, core_builtin_names, is_mir_supported_builtin, is_unsafe_builtin,
    lookup_builtin_decl,
};
pub use comptime::{
    ComptimeContext, eval_comptime_in_fn, expand_comptime_and_macros, expand_local_comptime_blocks,
};

/// Internal AST sentinel prefix encoding `unquote_ident(<expr>)` in declaration & pattern positions
/// inside `quote items { ... }` / `quote match_arms { ... }` blocks (resolved & validated during splicing).
pub const UNQUOTE_IDENT_NAME_PREFIX: &str = "$unquote_ident$";
/// Optional closing delimiter for `unquote_ident(<expr>)` segments inside dotted pattern names
/// so expressions containing `.` (e.g. `ir.KirOp.unquote_ident(row.0)`) are never split on `.`.
pub const UNQUOTE_IDENT_END_SENTINEL: &str = "$end_unquote$";
/// Internal AST sentinel prefix encoding `unquote(<expr>)` in match-arm pattern positions
/// inside `quote match_arms { ... }` / `comptime for` match arms (resolved during splicing).
pub const UNQUOTE_PAT_PREFIX: &str = "$unquote_pat$";

/// Splits a dotted symbol/pattern path on `.` while keeping any
/// `$unquote_ident$<expr>$end_unquote$` segment intact (even when `<expr>` contains `.`).
pub fn split_dotted_pattern_segments(s: &str) -> Vec<&str> {
    if !s.contains(UNQUOTE_IDENT_NAME_PREFIX) {
        return s.split('.').collect();
    }
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut seg_start = 0usize;
    let mut i = 0usize;
    let mut in_unquote = false;
    while i < bytes.len() {
        if !in_unquote && s[i..].starts_with(UNQUOTE_IDENT_NAME_PREFIX) {
            in_unquote = true;
            i += UNQUOTE_IDENT_NAME_PREFIX.len();
            continue;
        }
        if in_unquote && s[i..].starts_with(UNQUOTE_IDENT_END_SENTINEL) {
            in_unquote = false;
            i += UNQUOTE_IDENT_END_SENTINEL.len();
            continue;
        }
        if !in_unquote && bytes[i] == b'.' {
            out.push(&s[seg_start..i]);
            seg_start = i + 1;
        }
        i += 1;
    }
    out.push(&s[seg_start..]);
    out
}
pub use derive::expand_derives;
pub use desugar::{
    assert_post_expansion_closed, compound_assign_binop, desugar_compound_assign,
    desugar_let_tuple, desugar_match_pred,
};
pub use fmt::format_taut_source;
pub use gpu_ir::{
    GpuDispatchBinding, GpuDispatchContract, GpuFusionPlan, GpuGraphNode, GpuGraphPlan,
    GpuProgramAnalysis,
};
pub use hir::{
    ComptimeTypePropVal, GhostErasurePlan, IndexAssignKind, IndexTargetKind,
    IndexWritebackStrategy, ResolvedConversion, ResolvedDotVariant, ResolvedDropImpl,
    ResolvedGenericCall, ResolvedIndexAssignOp, ResolvedIndexOp, ResolvedMethodCall,
    ResolvedTraitImplMethod, VerifiedHir, expr_references_ghost_field, is_drop_trait_name,
    mangle_inherent_method_sym, mangle_interface_method_sym, mangle_mono_fn_name,
    mangle_top_fn_sym, mangle_type_for_mono, type_name_matches_drop_set,
};
pub use layout::*;
pub use literate::{
    DocBlockMode, DocCodeBlock, extract_html_blocks, extract_literate_taut,
    extract_markdown_blocks, has_literate_directive, has_no_run_directive, is_html_path,
    is_literate_module_path, is_markdown_path,
};
pub use node_id::{
    DesugarOrigin, NodeId, NodeProvenance, ProofKey, ProofSet, assign_missing_node_ids,
    assign_node_ids, collect_item_node_ids, collect_program_node_spans,
    mark_desugared_expr_provenance, mark_expanded_expr_provenance,
    mark_expanded_items_provenance, normalize_fn_node_ids,
};
pub use parser::{parse, parse_expr_str, parse_with_file_id, parse_with_recovery};
pub use span::{ParseError, Span};

/// Single source of truth for core unprefixed language attributes that require no `import`.
/// ALL domain attributes (`@gpu.*`, `@mem.*`, `@ffi.*`, `@verify.*`, `@evolve.*`, `@lock.*`,
/// `@sync.*`, `@web.*`, `@db.*`, `@serde.*`, and user domains) MUST be imported via `import`
/// (zero unimported fallback!).
pub fn is_builtin_attr_name(name: &str) -> bool {
    matches!(
        name,
        "test"
            | "bench"
            | "allow"
            | "deny"
            | "must_use"
            | "linear"
            | "derive"
            | "derive_impl"
            | "cfg"
            | "target"
            | "static_global"
            | "thread_local"
            | "inline"
            | "cold"
            | "musttail"
            | "codegen.musttail"
            | "codegen.link_section"
            | "codegen.naked"
            | "codegen.used"
            | "mem.align"
            | "mem.packed"
            | "mem.thread_local"
            | "layout.niche"
            | "doc"
            | "embed"
            | "no_prelude"
            | "builtin_attr"
            | "comptime.check"
    )
}

/// Active target environment for `@cfg(...)` / `@target(...)` conditional compilation (D-35).
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TargetCfg {
    pub os: String,
    pub arch: String,
    pub family: String,
    pub pointer_width: usize,
}

impl Default for TargetCfg {
    fn default() -> Self {
        Self::host()
    }
}

impl TargetCfg {
    pub fn host() -> Self {
        Self {
            os: std::env::consts::OS.to_string(),
            arch: std::env::consts::ARCH.to_string(),
            family: std::env::consts::FAMILY.to_string(),
            pointer_width: std::mem::size_of::<usize>() * 8,
        }
    }

    pub fn from_target_str(spec: &str) -> Self {
        let s = spec.trim().to_ascii_lowercase();
        let is_arm32 = !s.contains("aarch64")
            && !s.contains("arm64")
            && (s.contains("thumb")
                || s.contains("cortex-m")
                || s.starts_with("armv")
                || s.starts_with("armeb")
                || s.contains("armv7")
                || s.contains("armv6")
                || s.contains("arm32")
                || s == "arm"
                || s.starts_with("arm-")
                || s.ends_with("-arm")
                || s.contains("-arm-")
                || s.contains("stm32")
                || s.contains("rp2040"));
        let is_xtensa = s.contains("xtensa");
        let os = if s.contains("darwin") || s.contains("macos") || s.contains("apple") {
            "macos"
        } else if s.contains("windows") || s.contains("win32") || s.contains("msvc") || s.contains("mingw") {
            "windows"
        } else if s.contains("wasm") {
            "wasm32"
        } else if s.contains("freestanding")
            || s.contains("none")
            || s.contains("bare")
            || s.contains("cortex-m")
            || s.contains("stm32")
            || s.contains("rp2040")
            || s.contains("esp32")
        {
            "freestanding"
        } else if s.contains("linux") {
            "linux"
        } else if s.starts_with("thumb")
            || s.starts_with("armv7em")
            || s.starts_with("armv7m")
            || s.starts_with("armv6m")
        {
            "freestanding"
        } else {
            std::env::consts::OS
        };
        let arch = if s.contains("aarch64") || s.contains("arm64") {
            "aarch64"
        } else if s.contains("x86_64") || s.contains("amd64") {
            "x86_64"
        } else if s.contains("wasm32") || s == "wasm" {
            "wasm32"
        } else if s.contains("wasm64") {
            "wasm64"
        } else if s.contains("riscv64") {
            "riscv64"
        } else if s.contains("riscv32") || s.contains("esp32c3") || s.contains("esp32c6") {
            "riscv32"
        } else if is_arm32 {
            "arm"
        } else if is_xtensa {
            "xtensa"
        } else if s.contains("i686") || s.contains("i386") || s.contains("x86") {
            "x86"
        } else {
            std::env::consts::ARCH
        };
        let family = match os {
            "windows" => "windows",
            "wasm32" => "wasm",
            "freestanding" => "none",
            _ => "unix",
        };
        let pointer_width = match arch {
            "wasm32" | "riscv32" | "x86" | "arm" | "xtensa" => 32,
            _ => 64,
        };
        Self {
            os: os.to_string(),
            arch: arch.to_string(),
            family: family.to_string(),
            pointer_width,
        }
    }

    pub fn fingerprint(&self) -> String {
        format!("{}-{}-{}-{}", self.os, self.arch, self.family, self.pointer_width)
    }
}

std::thread_local! {
    static ACTIVE_TARGET_CFG: std::cell::RefCell<Option<TargetCfg>> = const { std::cell::RefCell::new(None) };
}

pub fn set_active_target_cfg(cfg: Option<TargetCfg>) {
    ACTIVE_TARGET_CFG.with(|slot| *slot.borrow_mut() = cfg);
}

pub(crate) fn swap_active_target_cfg(cfg: Option<TargetCfg>) -> Option<TargetCfg> {
    ACTIVE_TARGET_CFG.with(|slot| std::mem::replace(&mut *slot.borrow_mut(), cfg))
}

pub fn active_target_cfg() -> TargetCfg {
    ACTIVE_TARGET_CFG.with(|slot| {
        if let Some(c) = slot.borrow().as_ref() {
            return c.clone();
        }
        if let Ok(spec) = std::env::var("TAUT_TARGET")
            && !spec.trim().is_empty()
        {
            return TargetCfg::from_target_str(&spec);
        }
        TargetCfg::host()
    })
}

/// Validates `@cfg(...)` / `@target(...)` attribute arguments fail-closed (D-35).
pub fn validate_cfg_or_target_attr(attr: &Attr) -> Result<(), String> {
    if attr.args.is_empty() {
        return Err(format!("`@{}` requires at least one target predicate (e.g. `os = \"linux\"`)", attr.name));
    }
    for arg in &attr.args {
        if let Some(k) = &arg.key {
            match k.as_str() {
                "os" | "target_os" => {
                    let v = match &arg.value.kind {
                        ExprKind::Str(s) | ExprKind::Ident(s) => s.as_str(),
                        _ => return Err(format!("`@{}` key `{}` expects a string OS name", attr.name, k)),
                    };
                    if !matches!(v, "macos" | "darwin" | "linux" | "windows" | "wasm32" | "freestanding" | "unix") {
                        return Err(format!(
                            "unknown OS `{}` in `@{}`; expected one of `macos`, `linux`, `windows`, `unix`, `wasm32`, `freestanding`",
                            v, attr.name
                        ));
                    }
                }
                "arch" | "target_arch" => {
                    let v = match &arg.value.kind {
                        ExprKind::Str(s) | ExprKind::Ident(s) => s.as_str(),
                        _ => return Err(format!("`@{}` key `{}` expects a string architecture name", attr.name, k)),
                    };
                    if !matches!(v, "aarch64" | "arm64" | "arm" | "x86_64" | "amd64" | "wasm32" | "wasm64" | "riscv64" | "riscv32" | "xtensa" | "x86") {
                        return Err(format!(
                            "unknown arch `{}` in `@{}`; expected one of `aarch64`, `arm`, `x86_64`, `wasm32`, `wasm64`, `riscv64`, `riscv32`, `xtensa`, `x86`",
                            v, attr.name
                        ));
                    }
                }
                "family" | "target_family" => {
                    let v = match &arg.value.kind {
                        ExprKind::Str(s) | ExprKind::Ident(s) => s.as_str(),
                        _ => return Err(format!("`@{}` key `{}` expects a string family name", attr.name, k)),
                    };
                    if !matches!(v, "unix" | "windows" | "wasm" | "none") {
                        return Err(format!(
                            "unknown family `{}` in `@{}`; expected one of `unix`, `windows`, `wasm`, `none`",
                            v, attr.name
                        ));
                    }
                }
                "target_pointer_width" => {}
                other => {
                    return Err(format!(
                        "unknown predicate key `{}` in `@{}`; expected `os`, `arch`, `family`, or `target_pointer_width`",
                        other, attr.name
                    ));
                }
            }
        } else if let ExprKind::Call { callee, args } = &arg.value.kind {
            if !matches!(&callee.kind, ExprKind::Ident(f) if f == "not" && args.len() == 1) {
                return Err(format!("unsupported predicate call in `@{}` (only `not(...)` is allowed)", attr.name));
            }
        } else if let ExprKind::Ident(flag) = &arg.value.kind {
            if !matches!(flag.as_str(), "unix" | "windows" | "macos" | "darwin" | "linux" | "wasm32" | "freestanding" | "debug") {
                return Err(format!("unknown flag `{}` in `@{}`", flag, attr.name));
            }
        } else {
            return Err(format!("invalid predicate expression in `@{}`", attr.name));
        }
    }
    Ok(())
}

/// Canonical shared front-end expansion entrypoint used by `taut-pkg`, Playground, LSP, and lowering:
/// validates & evaluates `@cfg(...)` / `@target(...)`, expands `comptime`/macros (preserving provenance),
/// expands `@derive(...)`, assigns deterministic per-AST `NodeId`s, and enforces post-expansion AST closure (`D-03`).
pub fn expand_program(program: &mut Program) -> Result<(), String> {
    eval_cfg_attrs_checked(program)?;
    comptime::expand_comptime_and_macros(program)?;
    expand_derives(program);
    assign_node_ids(program);
    desugar::assert_post_expansion_closed(program)?;
    Ok(())
}

/// Validates every `@cfg(...)` / `@target(...)` attribute fail-closed, then drops disabled items.
pub fn eval_cfg_attrs_checked(program: &mut Program) -> Result<(), String> {
    let target = active_target_cfg();
    eval_cfg_attrs_checked_for(program, &target)
}

pub fn eval_cfg_attrs_checked_for(program: &mut Program, target: &TargetCfg) -> Result<(), String> {
    for item in &program.items {
        let attrs: &[Attr] = match item {
            Item::TypeAlias(d) => &d.attrs,
            Item::Record(d) => &d.attrs,
            Item::Enum(d) => &d.attrs,
            Item::Interface(d) => &d.attrs,
            Item::Impl(d) => &d.attrs,
            Item::Fn(d) => &d.attrs,
            Item::ExternFn(d) => &d.attrs,
            Item::Bitfield(d) => &d.attrs,
            Item::Union(d) => &d.attrs,
            Item::Const(d) => &d.attrs,
            Item::Macro(d) => &d.attrs,
            Item::AttrDecl(d) => &d.attrs,
            Item::Import { .. } | Item::ComptimeBlock(_) | Item::MacroCall { .. } => continue,
        };
        for attr in attrs {
            if attr.name == "cfg" || attr.name == "target" {
                validate_cfg_or_target_attr(attr)?;
            }
        }
    }
    eval_cfg_attrs_for(program, target);
    Ok(())
}

/// Evaluate `@cfg(...)` and `@target(...)` conditional compilation attributes and drop disabled items.
pub fn eval_cfg_attrs(program: &mut Program) {
    let target = active_target_cfg();
    eval_cfg_attrs_for(program, &target);
}

pub fn eval_cfg_attrs_for(program: &mut Program, target: &TargetCfg) {
    program.target_cfg = target.clone();
    program.items.retain(|item| {
        let (attrs, fid): (&[Attr], u32) = match item {
            Item::TypeAlias(d) => (&d.attrs, d.span.file_id),
            Item::Record(d) => (&d.attrs, d.span.file_id),
            Item::Enum(d) => (&d.attrs, d.span.file_id),
            Item::Interface(d) => (&d.attrs, d.span.file_id),
            Item::Impl(d) => (&d.attrs, d.span.file_id),
            Item::Fn(d) => (&d.attrs, d.span.file_id),
            Item::ExternFn(d) => (&d.attrs, d.span.file_id),
            Item::Bitfield(d) => (&d.attrs, d.span.file_id),
            Item::Union(d) => (&d.attrs, d.span.file_id),
            Item::Const(d) => (&d.attrs, d.span.file_id),
            Item::Macro(d) => (&d.attrs, d.span.file_id),
            Item::AttrDecl(d) => (&d.attrs, d.span.file_id),
            Item::Import { .. }
            | Item::ComptimeBlock(_)
            | Item::MacroCall { .. } => return true,
        };
        let mut has_cfg_or_target = false;
        let mut keep = true;
        for a in attrs {
            if a.name == "cfg" || a.name == "target" {
                has_cfg_or_target = true;
                if !eval_cfg_attr(a, target) {
                    keep = false;
                }
            }
        }
        if has_cfg_or_target {
            program.target_filtered_files.insert(fid);
        }
        keep
    });
}

fn eval_cfg_attr(attr: &Attr, target: &TargetCfg) -> bool {
    for arg in &attr.args {
        if let Some(k) = &arg.key {
            let val = match &arg.value.kind {
                ExprKind::Str(s) | ExprKind::Ident(s) => s.as_str(),
                ExprKind::Int(n) => {
                    if k == "target_pointer_width" {
                        if (*n as usize) != target.pointer_width {
                            return false;
                        }
                        continue;
                    }
                    ""
                }
                _ => "",
            };
            match k.as_str() {
                "os" | "target_os" => {
                    let norm = if val == "darwin" { "macos" } else { val };
                    if norm == "unix" {
                        if target.family != "unix" {
                            return false;
                        }
                    } else if norm != target.os {
                        return false;
                    }
                }
                "arch" | "target_arch" => {
                    let norm = match val {
                        "arm64" => "aarch64",
                        "amd64" => "x86_64",
                        other => other,
                    };
                    if norm != target.arch {
                        return false;
                    }
                }
                "family" | "target_family" => {
                    if val != target.family {
                        return false;
                    }
                }
                "target_pointer_width" => {
                    let expected = target.pointer_width.to_string();
                    if val != expected {
                        return false;
                    }
                }
                _ => return false,
            }
        } else if let ExprKind::Call { callee, args } = &arg.value.kind {
            if let ExprKind::Ident(fname) = &callee.kind {
                if fname == "not" && args.len() == 1 {
                    let inner_attr = Attr {
                        name: "cfg".into(),
                        source_name: None,
                        args: vec![AttrArg {
                            key: args[0].name.clone(),
                            value: args[0].value.clone(),
                        }],
                        span: attr.span,
                    };
                    if eval_cfg_attr(&inner_attr, target) {
                        return false;
                    }
                }
            }
        } else if let ExprKind::Ident(flag) = &arg.value.kind {
            match flag.as_str() {
                "unix" => {
                    if target.family != "unix" {
                        return false;
                    }
                }
                "windows" => {
                    if target.os != "windows" {
                        return false;
                    }
                }
                "macos" | "darwin" => {
                    if target.os != "macos" {
                        return false;
                    }
                }
                "linux" => {
                    if target.os != "linux" {
                        return false;
                    }
                }
                "wasm32" => {
                    if target.os != "wasm32" {
                        return false;
                    }
                }
                "freestanding" => {
                    if target.os != "freestanding" {
                        return false;
                    }
                }
                "debug" => {
                    if !cfg!(debug_assertions) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_date_and_refinements() {
        let src = r#"
pub alias Amount = Int64 where self > 0
pub alias Odd = Int64 where self % 2 != 0
pub alias Even = Int64 where self % 2 == 0

pub pure fn is_leap_year(y Int) Bool {
    (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}

pub pure fn days_in_month(y Int, m Int where 1 <= self && self <= 12) Int
    ensures 28 <= result && result <= 31
{
    match m {
        2 => if is_leap_year(y) { 29 } else { 28 }
        4 | 6 | 9 | 11 => 30
        _ => 31
    }
}

pub record Date {
    year  Int where 1 <= self && self <= 9999
    month Int where 1 <= self && self <= 12
    day   Int where 1 <= self && self <= days_in_month(year, month)
}
"#;
        let prog = parse(src).expect("should parse Date example");
        assert_eq!(prog.items.len(), 6);
    }

    #[test]
    fn parses_evolution_and_distributed_views() {
        let src = r#"
import taut_evolve.evolve
import std.sync as sync
@evolve.schema("billing.Order", storage = "orders")
pub record Order {
    @evolve.field(1) id Int64
    @evolve.field(2) amount Int64 where self > 0
}

@evolve.archive
pub record ZeroOrder {
    order_id Int64
    amount Int64 where self == 0
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = downgrade_order, retain = ["note"])
pub pure fn upgrade_order(old Order@v1) (Order@v2, Option[ZeroOrder]) {
    if old.amount == 0 {
        (Order@v2 { id = old.id, amount = 1 }, Some(ZeroOrder { order_id = old.id, amount = 0 }))
    } else {
        (Order@v2 { id = old.id, amount = old.amount }, None)
    }
}

pub pure fn downgrade_order(new Order@v2, arch Option[ZeroOrder]) Order@v1 {
    Order@v1 { id = new.id, amount = new.amount }
}

@sync.view("tasks.list", durability = "Reconstructible", max_items = 1000, max_payload = 16 MiB, max_frame = 4 MiB, journal_budget = 16 MiB, offline_recovery = "BoundedReset")
pub record TasksListView {
    task_id Text
}
"#;
        let prog = parse(src).expect("should parse @evolve.* and @sync.view");
        let user_items = prog
            .items
            .iter()
            .filter(|it| match it {
                Item::Record(r) => r.span.file_id == 0,
                Item::Fn(f) => f.span.file_id == 0,
                _ => false,
            })
            .count();
        assert_eq!(user_items, 5);
    }

    #[test]
    fn parses_systems_syntax_and_computes_exact_c_layouts() {
        let src = r#"
import std.ffi
pub const MAGIC UInt32 = 0xDEAD_BEEF

@ffi.repr(C)
pub record PacketHdr {
    ver  UInt8
    len  UInt32
    tag  UInt16
}

@ffi.packed
pub record PackedHdr {
    ver  UInt8
    len  UInt32
    tag  UInt16
}

@ffi.align(64)
pub record CacheAligned {
    val Int64
}

@ffi.repr(C)
pub union FloatBits {
    f Float32
    u UInt32
}

@ffi.repr(UInt16)
pub record TcpFlags {
    data_offset UInt16 : 4
    reserved    UInt16 : 3
    syn         UInt16 : 1
    ack         UInt16 : 1
}

@ffi.link("m")
extern "C" {
    fn sin(x Float64) Float64
    fn printf(fmt Ptr[UInt8], ...) Int32
}

@cfg(os = "nonexistent_os")
pub fn dropped_by_cfg() Int { 1 }

pub unsafe fn demo(p Ptr[UInt8]) Int {
    let arr [UInt8; 16] = [0; 16]
    defer { discard arr[0] }
    let x = (~0b1010).wrapping_as(UInt32)
    let y = unsafe { sin(1.0) }
    0
}
"#;
        let prog = parse(src).expect("systems syntax should parse cleanly");
        assert!(!prog.items.iter().any(|i| matches!(i, Item::Fn(f) if f.name == "dropped_by_cfg")));
        let eng = LayoutEngine::from_program(&prog);
        let c_hdr = eng.struct_layout("PacketHdr").unwrap();
        assert_eq!(c_hdr.size, 12);
        assert_eq!(c_hdr.align, 4);
        assert_eq!(eng.offset_of("PacketHdr", "ver"), Some(0));
        assert_eq!(eng.offset_of("PacketHdr", "len"), Some(4));
        assert_eq!(eng.offset_of("PacketHdr", "tag"), Some(8));

        let p_hdr = eng.struct_layout("PackedHdr").unwrap();
        assert_eq!(p_hdr.size, 7);
        assert_eq!(p_hdr.align, 1);
        assert_eq!(eng.offset_of("PackedHdr", "len"), Some(1));
        assert_eq!(eng.offset_of("PackedHdr", "tag"), Some(5));

        let ca = eng.struct_layout("CacheAligned").unwrap();
        assert_eq!(ca.size, 64);
        assert_eq!(ca.align, 64);

        let ul = eng.union_layout("FloatBits").unwrap();
        assert_eq!(ul.size, 4);
        assert_eq!(ul.align, 4);

        let bf = eng.bitfield_layout("TcpFlags").unwrap();
        assert_eq!(bf.backing, ScalarKind::U16);
        assert_eq!(bf.total_bits, 9);
        assert_eq!(bf.fields[2].name, "syn");
        assert_eq!(bf.fields[2].bit_offset, 7);
        assert_eq!(bf.fields[2].mask, 1);
    }

    #[test]
    fn parses_and_expands_comptime_macros_and_reflection() {
        let src = r#"
pub record User {
    id   Int
    name Text
}

pub macro double_val(x) {
    (x + x)
}

comptime fn gen_const(name Text, val Int) Text {
    "pub const " ++ name ++ " Int = " ++ int_to_text(val)
}

gen_const!("MAGIC_NUM", 42)

comptime {
    "pub pure fn comptime_generated() Int { " ++ int_to_text(field_count[User]()) ++ " }"
}

pub attr route_get(path Text)

@route_get("/ping")
pub fn ping() Int { 200 }

pub fn main() Int {
    let a = comptime { 20 + 1 }
    let b = double_val!(a)
    let c = comptime if has_field[User]("name") { 1 } else { 0 }
    let r = comptime { len(fns_with_attr(attr_id(route_get))) }
    b + c + r + MAGIC_NUM + comptime_generated()
}
"#;
        let mut prog = parse(src).expect("comptime/macro syntax must parse");
        expand_comptime_and_macros(&mut prog).expect("comptime expansion must succeed");
        assert!(
            prog.items.iter().any(|i| matches!(i, Item::Const(c) if c.name == "MAGIC_NUM")),
            "typed generator macro must emit MAGIC_NUM const"
        );
        assert!(
            prog.items.iter().any(|i| matches!(i, Item::Fn(f) if f.name == "comptime_generated")),
            "top-level comptime block must emit comptime_generated fn"
        );
        assert!(
            !prog.items.iter().any(|i| matches!(i, Item::Fn(f) if f.is_comptime)),
            "comptime-only generator fns must be stripped after expansion"
        );
    }

    #[test]
    fn converged_core_keywords_allow_former_domain_words_as_idents_and_reject_pruned_syntax() {
        // 1. All 28 former domain/contract/dead keywords work freely as ordinary variable & field names!
        let ok_src = r#"
pub record Metrics {
    stream        Int
    view          Int
    output        Int
    from          Int
    bounds        Int
    policy        Int
    archive       Int
    retain        Int
    allow_loss    Int
    bind          Int
    pacing        Int
    local_storage Int
    protocol      Int
    laws          Int
    lock_lattice  Int
    evolution     Int
    old           Int
    forall        Int
    requires      Int
    ensures       Int
    invariant     Int
    decreases     Int
    move          Int
    distinct      Int
    satisfies     Int
    fault_model   Int
    reactive      Int
    subscriber    Int
    test          Int
    bitfield      Int
    lemma         Int
}

pub pure fn use_names(old Int, output Int, view Int, stream Int, move Int, distinct Int, test Int, bitfield Int) Int
    requires old >= 0
    ensures result >= old(old)
{
    let policy = output + view
    let archive = stream + move + distinct
    let requires = 1
    let ensures = 2
    let invariant = 3
    let decreases = 4
    let lemma = test + bitfield
    old + policy + archive + requires + ensures + invariant + decreases + lemma
}
"#;
        let prog = parse(ok_src).expect("former domain/contract keywords must parse as ordinary idents");
        assert_eq!(prog.items.len(), 2);

        // 2. Removed redundant/dead & legacy DSL syntax must be rejected cleanly!
        for (label, bad_src) in [
            ("dead distinct keyword", "pub distinct type Id = Int\n"),
            ("dead move keyword", "pub fn f(x Int) Int { (move x) }\n"),
            ("dead T implements I infix", "pub fn f() Bool { (Int implements Eq) }\n"),
            ("dead quote decl alias", "pub macro m() { quote decl { pub fn f() Int { 1 } } }\n"),
            ("dead macro fat-arrow shorthand", "pub macro m(x) => x + 1\n"),
            ("dead inline record method", "pub record R { x Int\n fn get(self) Int { self.x } }\n"),
            ("dead record invariant clause", "pub record R { x Int\n invariant pos: x > 0 }\n"),
            ("dead non-range forall binder", "pub pure fn f(x Int) Bool { (forall y Int => y == x) }\n"),
            ("dead @axis block sugar", "pub record R { @axis(Intent) { x Int } }\n"),
            ("removed evolution DSL", "evolution Order: v1 <-> v2 { }\n"),
            ("removed protocol DSL", "pub protocol state_machine P { state { x Int = 0 } }\n"),
            ("removed lock_lattice DSL", "pub lock_lattice L { A < B }\n"),
            ("removed stream DSL", "pub stream S(id Text) Text { }\n"),
            ("removed reactive view DSL", "pub reactive view V(id Text) { }\n"),
            ("removed subscriber DSL", "pub subscriber Sub(id Text) { }\n"),
            ("removed lemma keyword", "lemma add_comm(a Int, b Int) ensures a + b == b + a {}\n"),
            ("removed bitfield keyword", "pub bitfield F : UInt16 { syn : 1 }\n"),
            ("removed test fn keyword", "test fn t() { assert true }\n"),
            ("removed @ghost fn attr", "@ghost pure fn g() Int { 0 }\n"),
            ("removed @ghost field attr", "pub record R { @ghost g Bool }\n"),
            ("removed ghost let single-stmt", "pub fn f() Int { ghost let x = 1\n 0 }\n"),
            ("removed ghost assert single-stmt", "pub fn f() Int { ghost assert true\n 0 }\n"),
            ("removed @bitfield attr", "@bitfield(UInt16) pub record F { @bits(1) syn UInt16 }\n"),
            ("removed @bits attr", "pub record F { @bits(1) syn UInt16 }\n"),
            ("removed standalone let _ =", "pub fn f() Int { let _ = 1\n 0 }\n"),
            ("removed standalone _ =", "pub fn f() Int { _ = 1\n 0 }\n"),
            ("legacy dotted pub attr decl", "pub attr my_domain.cmd(x Text)\n"),
        ] {
            assert!(
                parse(bad_src).is_err(),
                "removed syntax `{label}` must be rejected, but parsed cleanly:\n{bad_src}"
            );
        }
    }

    #[test]
    fn generic_comptime_reflection_layout_and_derive_impl_precedence() {
        let src = r#"
import std.ffi
import taut_db.ddl as db

pub attr tag(label Text)
pub attr cmd(name Text, mode Text)

pub type Port = Int where self >= 1 && self <= 65535

@ffi.repr(C)
@tag("gpu_ubo")
@derive(Eq)
pub record Vec4Ubo {
    x Float32
    y Float32
    z Float32
    w Float32
}

@tag("entity")
pub record ServerCfg {
    @db.col("listen_port")
    port Port
    max_conns Int where self > 0
}

@cmd("ping", mode = "fast")
pub fn handle_ping(x Int) Int { x }

@derive_impl(Eq)
comptime fn custom_eq(info TypeInfo) Text {
    "impl Eq for " ++ info.name ++ " {\n    pub pure fn eq(self, other " ++ info.name ++ ") Bool { true }\n}\n"
}

comptime {
    comptime_assert(size_of[Vec4Ubo]() == 16, "Vec4Ubo must be 16 bytes")
    comptime_assert(align_of[Vec4Ubo]() == 4, "Vec4Ubo align must be 4")
    comptime_assert(offset_of(Vec4Ubo, "w") == 12, "w offset must be 12")
    comptime_assert(offset_of[Vec4Ubo]("z") == 8, "z offset must be 8")

    let cmds = fns_with_attr(attr_id(cmd))
    comptime_assert(len(cmds) == 1, "expected 1 cmd fn")
    comptime_assert(cmds[0].name == "handle_ping", "cmd fn name")
    comptime_assert(cmds[0].arg == "ping", "cmd arg0")
    comptime_assert(attr_named_arg(cmds[0], attr_id(cmd), "mode") == "fast", "named arg mode")

    let recs = records_with_attr(attr_id(tag))
    comptime_assert(len(recs) == 2, "expected 2 tag records")

    let cfg = type_info[ServerCfg]()
    comptime_assert(cfg.fields[0].base_ty == "Int", "Port base_ty must be Int")
    comptime_assert(contains(cfg.fields[0].refinement, "65535"), "Port refinement exposed")
    comptime_assert(attr_arg(cfg.fields[0], attr_id(db.col)) == "listen_port", "field attr_arg")
    comptime_assert(contains(cfg.fields[1].refinement, "self > 0"), "inline refinement exposed")
    ""
}
"#;
        let mut prog = parse(src).expect("generic reflection program must parse & expand");
        expand_derives(&mut prog);
        // Exactly ONE `impl Eq for Vec4Ubo` (from `@derive_impl(Eq)`), NOT duplicated by `derive.rs`!
        let eq_impls: Vec<_> = prog
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i,
                    Item::Impl(imp)
                        if imp.target_ty.display_name() == "Vec4Ubo"
                            && imp.interface.as_ref().is_some_and(|x| x.display_name() == "Eq")
                )
            })
            .collect();
        assert_eq!(eq_impls.len(), 1, "user @derive_impl(Eq) must override derive.rs without duplicate impl");
    }

    #[test]
    fn balanced_concat_avoids_debug_stack_overflow() {
        fn expr_depth(e: &Expr) -> usize {
            match &e.kind {
                ExprKind::Binary { left, right, .. } => 1 + expr_depth(left).max(expr_depth(right)),
                _ => 1,
            }
        }

        // 2,000 chained `++` terms would overflow debug Drop stack if left-leaning;
        // balanced folding bounds AST depth to O(log N).
        let mut src = String::from("pub pure fn big() Text {\n    \"s0\"");
        for i in 1..2000 {
            src.push_str(&format!(" ++ \"s{i}\""));
        }
        src.push_str("\n}\n");
        let prog = parse(&src).expect("2000-term concat chain should parse");
        if let Item::Fn(f) = &prog.items[0] {
            let tail = f.body.tail.as_ref().expect("tail expr");
            let depth = expr_depth(tail);
            assert!(
                depth <= 16,
                "expected O(log N) balanced concat depth <= 16, got {depth}"
            );
        } else {
            panic!("expected fn item");
        }
        drop(prog);

        // Also parse & drop the real 515-term packages/taut-nn/gpu/transformer_tpu.taut in debug mode!
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let tpu_path = repo_root.join("packages/taut-nn/gpu/transformer_tpu/transformer_tpu.taut");
        if tpu_path.exists() {
            let tpu_src = std::fs::read_to_string(&tpu_path).unwrap();
            let tpu_prog = parse(&tpu_src).expect("transformer_tpu.taut should parse cleanly");
            assert!(!tpu_prog.items.is_empty());
            drop(tpu_prog);
        }
    }

    #[test]
    fn unquote_ident_in_quote_items_decl_names_and_soundness_guards() {
        // 1. Positive: `unquote_ident(expr)` directly in `fn`, `const`, `record`, `enum`, `type`
        //    declaration names inside `quote items`, plus expression concat, declarative macros,
        //    backward-compatible `let __unquote_fn = nm`, and literal `fn unquote_ident(x Int)`.
        let ok_src = r#"
comptime fn gen_table() Any {
    let f1 = "enc_add"
    let suffix = "sub"
    let cname = "ENC_BIAS"
    let rname = "EncWord"
    let ename = "EncKind"
    let tname = "EncId"
    let __unquote_fn = "enc_legacy"
    let base = 100
    quote items {
        pub const unquote_ident(cname) Int = unquote(base)
        pub record unquote_ident(rname) { word Int }
        pub enum unquote_ident(ename) { Add, Sub }
        pub type unquote_ident(tname) = Int
        pub pure fn unquote_ident(f1)(a Int, b Int) Int { a + b + unquote(base) }
        pub pure fn unquote_ident("enc_" ++ suffix)(a Int, b Int) Int { a - b }
        pub pure fn __unquote_fn(x Int) Int { x + 1 }
    }
}
comptime { gen_table() }

pub macro def_const_getter(nm, v) {
    quote items {
        pub pure fn unquote_ident(nm)() Int { unquote(v) }
    }
}
def_const_getter!(get_alpha, 11)
def_const_getter!("get_" ++ "beta", 22)

pub pure fn unquote_ident(x Int) Int { x * 2 }
"#;
        // Formatter must preserve & format `quote items { ... unquote_ident(...) ... }` idempotently.
        let fmt1 = format_taut_source(ok_src);
        let fmt2 = format_taut_source(&fmt1);
        assert_eq!(fmt1, fmt2, "unquote_ident decl-name formatting must be idempotent");

        let mut prog = parse(&fmt1).expect("unquote_ident declaration names must parse & expand");
        expand_program(&mut prog).expect("expand_program must succeed and satisfy post-expansion closure");

        let has_fn = |n: &str| prog.items.iter().any(|it| matches!(it, Item::Fn(f) if f.name == n));
        let has_const = |n: &str| prog.items.iter().any(|it| matches!(it, Item::Const(c) if c.name == n));
        let has_rec = |n: &str| prog.items.iter().any(|it| matches!(it, Item::Record(r) if r.name == n));
        let has_enum = |n: &str| prog.items.iter().any(|it| matches!(it, Item::Enum(e) if e.name == n));
        let has_type = |n: &str| prog.items.iter().any(|it| matches!(it, Item::TypeAlias(t) if t.name == n));

        assert!(has_const("ENC_BIAS"), "dynamic const name missing");
        assert!(has_rec("EncWord"), "dynamic record name missing");
        assert!(has_enum("EncKind"), "dynamic enum name missing");
        assert!(has_type("EncId"), "dynamic type alias name missing");
        assert!(has_fn("enc_add"), "dynamic fn unquote_ident(f1) missing");
        assert!(has_fn("enc_sub"), "dynamic fn unquote_ident(\"enc_\" ++ suffix) missing");
        assert!(has_fn("enc_legacy"), "legacy __unquote_fn compatibility missing");
        assert!(has_fn("get_alpha"), "macro bare-ident unquote_ident(nm) missing");
        assert!(has_fn("get_beta"), "macro text-expr unquote_ident(nm) missing");
        assert!(has_fn("unquote_ident"), "literal fn unquote_ident(x Int) must remain intact");

        // 2. Negative controls (fail-closed identifier validation against AST injection / keywords):
        for bad in ["", "fn", "match", "true", "123abc", "bad-name", "foo bar"] {
            let bad_src = format!(
                "comptime fn g() Any {{ let nm = {:?}; quote items {{ pub pure fn unquote_ident(nm)() Int {{ 1 }} }} }}\ncomptime {{ g() }}\n",
                bad
            );
            let err = parse(&bad_src)
                .expect_err(&format!("invalid identifier `{}` MUST fail closed", bad));
            assert!(
                err.message.contains("unquote_ident"),
                "expected clear unquote_ident error for `{:?}`, got: {}",
                bad,
                err.message
            );
        }

        // 3. Post-expansion closure guard rejects any leaked sentinel name.
        let mut leaked = parse("pub pure fn ok() Int { 1 }\n").unwrap();
        if let Item::Fn(ref mut f) = leaked.items[0] {
            f.name = format!("{}nm", UNQUOTE_IDENT_NAME_PREFIX);
        }
        let cerr = assert_post_expansion_closed(&leaked)
            .expect_err("leaked $unquote_ident$ sentinel MUST fail post-expansion closure");
        assert!(cerr.contains("post-expansion closure violation"));
    }

    #[test]
    fn triple_quoted_strings_strip_indented_closing_delimiter_line() {
        let src = r#"
pub fn f() (Text, Text, Text, Text) {
    let a = """
        line1
        line2
    """
    let b = """
        line1
        line2
"""
    let c = """inline   """
    let x = 42
    let d = f"""
        val={x}
        ok
    """
    (a, b, c, d)
}
"#;
        let toks = lexer::lex(src).expect("lex triple-quoted strings");
        let strs: Vec<&str> = toks
            .iter()
            .filter_map(|t| match &t.kind {
                lexer::TokenKind::Str(s) => Some(s.as_str()),
                _ => None,
            })
            .collect();
        let fstrs: Vec<&str> = toks
            .iter()
            .filter_map(|t| match &t.kind {
                lexer::TokenKind::FStr(s) => Some(s.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(strs, vec!["line1\nline2", "line1\nline2", "inline   "]);
        assert_eq!(fstrs, vec!["val={x}\nok"]);
    }

    #[test]
    fn d62_d63_d64a_syntax_and_expansion() {
        // D-62: `@linear pub record`, `@linear record`, `@linear pub ghost record`, `@linear ghost record`
        // parse cleanly with `is_linear == true`, while `linear` works as an ordinary identifier.
        let ok_src = r#"
@linear pub record Lease {
    pub id Int
    secret Bool
}

@linear record PrivLease {
    fd Int
}

@linear pub ghost record GhostTok {
    pub tag Int
}

pub fn use_ident() Int {
    let linear = 42
    linear
}

@derive(Eq)
pub type Port = Int where self >= 1 && self <= 65535
"#;
        let mut prog = parse(ok_src).expect("D-62/D-63/D-64a valid syntax must parse");
        match &prog.items[0] {
            Item::Record(r) => {
                assert!(r.is_linear && r.is_pub && !r.is_ghost);
                assert!(r.fields[0].is_pub, "D-63 `pub id Int` must set is_pub=true");
                assert!(!r.fields[1].is_pub, "D-63 `secret Bool` must default to is_pub=false");
            }
            other => panic!("expected Record, got {:?}", other),
        }
        match &prog.items[1] {
            Item::Record(r) => assert!(r.is_linear && !r.is_pub && !r.is_ghost),
            other => panic!("expected Record, got {:?}", other),
        }
        match &prog.items[2] {
            Item::Record(r) => assert!(r.is_linear && r.is_pub && r.is_ghost),
            other => panic!("expected Record, got {:?}", other),
        }

        // D-62: Legacy `linear record` / `ghost linear record` and `@linear` on non-records MUST be rejected.
        for bad in [
            "pub linear record OldTok { id Int }",
            "linear record OldTok { id Int }",
            "pub ghost linear record OldGhost { id Int }",
            "@linear pub fn not_a_record() Int { 1 }",
        ] {
            let err = parse(bad).expect_err(&format!("legacy/invalid `{}` must fail parsing", bad));
            assert!(
                err.message.contains("D-62") || err.message.contains("@linear"),
                "expected D-62 guidance for `{}`, got: {}",
                bad,
                err.message
            );
        }

        // D-64a: `expand_program` auto-synthesizes `Port.try_from(v Int) Option[Port]`.
        expand_program(&mut prog).expect("expand_program must synthesize Port.try_from");
        let has_try_from = prog.items.iter().any(|it| {
            matches!(
                it,
                Item::Impl(imp)
                    if imp.interface.is_none()
                        && matches!(&imp.target_ty, TypeExpr::Named { name, .. } if name == "Port")
                        && imp.methods.iter().any(|m| m.name == "try_from" && m.is_pure && m.is_pub)
            )
        });
        assert!(has_try_from, "D-64a: expected auto-synthesized `Port::try_from` in expanded AST");
    }

    #[test]
    fn instantiate_alias_predicate_respects_local_block_let_shadowing() {
        let prog = parse(
            r#"
pub type ShadowLet[N] = Int where self == (if true {
    let N = 2
    N
} else {
    N
})
"#,
        )
        .expect("parse ShadowLet");
        let Item::TypeAlias(ta) = &prog.items[0] else {
            panic!("expected TypeAlias");
        };
        let arg_1 = TypeExpr::Named {
            name: "1".into(),
            version: None,
            args: vec![],
            span: ta.span,
        };
        let inst = instantiate_alias_predicate(ta, &[arg_1]).expect("instantiated predicate");
        let ExprKind::Binary { right, .. } = &inst.kind else {
            panic!("expected Binary eq, got {:?}", inst.kind);
        };
        let ExprKind::If {
            then_block,
            else_branch,
            ..
        } = &right.kind
        else {
            panic!("expected If, got {:?}", right.kind);
        };
        // Inside `then_block`, `let N = 2` shadows `N`, so tail MUST stay `Ident("N")` (NOT `Int(1)`)!
        assert!(
            matches!(
                then_block.tail.as_deref().map(|e| &e.kind),
                Some(ExprKind::Ident(s)) if s == "N"
            ),
            "shadowed `N` inside `then_block` MUST remain `Ident(N)`, got {:?}",
            then_block.tail
        );
        // Inside `else_branch`, `N` is unshadowed and MUST be substituted to `Int(1)`!
        let else_tail = match else_branch.as_deref().map(|e| &e.kind) {
            Some(ExprKind::Block(b)) => b.tail.as_deref().map(|e| &e.kind),
            other => other,
        };
        assert!(
            matches!(else_tail, Some(ExprKind::Int(1))),
            "unshadowed `N` in `else_branch` MUST substitute to `1`, got {:?}",
            else_branch
        );
    }

    #[test]
    fn instantiate_alias_predicate_avoids_capture_in_let_tuple_for_quantifier_lambda_and_match() {
        let mk_arg = |name: &str, span| TypeExpr::Named {
            name: name.into(),
            version: None,
            args: vec![],
            span,
        };

        // 1. `let K = 2; let y = N; y + K` with `N -> K` MUST alpha-rename `K` so `y = K` is uncaptured!
        let p1 = parse("pub type A[N] = Int where self == { let K = 2; let y = N; y + K }").unwrap();
        let Item::TypeAlias(ta1) = &p1.items[0] else { panic!() };
        let inst1 = instantiate_alias_predicate(ta1, &[mk_arg("K", ta1.span)]).unwrap();
        let ExprKind::Binary { right, .. } = &inst1.kind else { panic!() };
        let ExprKind::Block(b1) = &right.kind else { panic!() };
        let Stmt::Let { name: k_fresh, .. } = &b1.stmts[0] else { panic!() };
        assert_ne!(k_fresh, "K", "let binder K must be alpha-renamed to avoid capturing N -> K");
        assert!(matches!(&b1.stmts[1], Stmt::Let { name, value, .. } if name == "y" && matches!(&value.kind, ExprKind::Ident(s) if s == "K")));
        assert!(matches!(
            b1.tail.as_deref().map(|e| &e.kind),
            Some(ExprKind::Binary { left, right, .. })
                if matches!(&left.kind, ExprKind::Ident(l) if l == "y")
                && matches!(&right.kind, ExprKind::Ident(r) if r == k_fresh)
        ));

        // 2. `let (K, z) = (N, 1); K + N + z` with `N -> K` MUST alpha-rename tuple binder `K`!
        let p2 = parse("pub type B[N] = Int where self == { let (K, z) = (N, 1); K + N }").unwrap();
        let Item::TypeAlias(ta2) = &p2.items[0] else { panic!() };
        let inst2 = instantiate_alias_predicate(ta2, &[mk_arg("K", ta2.span)]).unwrap();
        let ExprKind::Binary { right, .. } = &inst2.kind else { panic!() };
        let ExprKind::Block(b2) = &right.kind else { panic!() };
        let Stmt::LetTuple { names, value, .. } = &b2.stmts[0] else { panic!() };
        assert_ne!(names[0], "K", "LetTuple binder K must be alpha-renamed");
        assert_eq!(names[1], "z");
        assert!(matches!(&value.kind, ExprKind::Tuple(es) if matches!(&es[0].kind, ExprKind::Ident(s) if s == "K")));
        assert!(matches!(
            b2.tail.as_deref().map(|e| &e.kind),
            Some(ExprKind::Binary { left, right, .. })
                if matches!(&left.kind, ExprKind::Ident(l) if l == &names[0])
                && matches!(&right.kind, ExprKind::Ident(r) if r == "K")
        ));

        // 3. `for K in 0..N { K + N }` with `N -> K` MUST alpha-rename `for` binder `K`!
        let p3 = parse("pub type C[N] = Int where self == { for K in 0..N { K + N }; 0 }").unwrap();
        let Item::TypeAlias(ta3) = &p3.items[0] else { panic!() };
        let inst3 = instantiate_alias_predicate(ta3, &[mk_arg("K", ta3.span)]).unwrap();
        let ExprKind::Binary { right, .. } = &inst3.kind else { panic!() };
        let ExprKind::Block(b3) = &right.kind else { panic!() };
        let Stmt::For { binding: ForBinding::Ident(fk), iter, body, .. } = &b3.stmts[0] else { panic!() };
        assert_ne!(fk, "K", "For binder K must be alpha-renamed");
        assert!(matches!(&iter.kind, ExprKind::Range { end, .. } if matches!(&end.kind, ExprKind::Ident(s) if s == "K")));
        assert!(matches!(
            body.tail.as_deref().map(|e| &e.kind),
            Some(ExprKind::Binary { left, right, .. })
                if matches!(&left.kind, ExprKind::Ident(l) if l == fk)
                && matches!(&right.kind, ExprKind::Ident(r) if r == "K")
        ));

        // 4. `forall K in 0..N: K < N` with `N -> K` MUST alpha-rename quantifier binder `K`!
        let p4 = parse("pub type D[N] = Int where forall K in 0..N: K < N").unwrap();
        let Item::TypeAlias(ta4) = &p4.items[0] else { panic!() };
        let inst4 = instantiate_alias_predicate(ta4, &[mk_arg("K", ta4.span)]).unwrap();
        let ExprKind::Quantifier { var, hi, body, .. } = &inst4.kind else { panic!() };
        assert_ne!(var, "K", "Quantifier binder K must be alpha-renamed");
        assert!(matches!(&hi.kind, ExprKind::Ident(s) if s == "K"));
        assert!(matches!(
            &body.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(l) if l == var)
                && matches!(&right.kind, ExprKind::Ident(r) if r == "K")
        ));

        // 5. `match N { k => k + N }` with `N -> k` MUST alpha-rename match binder `k`!
        let p5 = parse("pub type E[N] = Int where self == (match N { k => k + N })").unwrap();
        let Item::TypeAlias(ta5) = &p5.items[0] else { panic!() };
        let inst5 = instantiate_alias_predicate(ta5, &[mk_arg("k", ta5.span)]).unwrap();
        let ExprKind::Binary { right, .. } = &inst5.kind else { panic!() };
        let ExprKind::Match { scrutinee, arms } = &right.kind else { panic!() };
        assert!(matches!(&scrutinee.kind, ExprKind::Ident(s) if s == "k"));
        let Pattern::Ident(mk, _) = &arms[0].patterns[0] else { panic!() };
        assert_ne!(mk, "k", "Match pattern binder k must be alpha-renamed");
        assert!(matches!(
            &arms[0].body.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(l) if l == mk)
                && matches!(&right.kind, ExprKind::Ident(r) if r == "k")
        ));

        // 6. Lambda `|k| k + N` with `N -> k` cleanly alpha-renames binder `k` without capture!
        let p6 = parse("pub type F[N] = Int where self == ((|k| k + N)(1))").unwrap();
        let Item::TypeAlias(ta6) = &p6.items[0] else { panic!() };
        let inst6 = instantiate_alias_predicate(ta6, &[mk_arg("k", ta6.span)]).unwrap();
        let ExprKind::Binary { right, .. } = &inst6.kind else { panic!() };
        let ExprKind::Call { callee, .. } = &right.kind else { panic!() };
        let ExprKind::Lambda { params, body, .. } = &callee.kind else { panic!() };
        assert_ne!(params[0].name, "k", "Lambda binder k must be alpha-renamed");
        assert!(matches!(
            &body.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(l) if l == &params[0].name)
                && matches!(&right.kind, ExprKind::Ident(r) if r == "k")
        ));

        // 7. Colliding local binder in direct callee position (`{ let g = 0; let k = g; k(N) + k }`
        //    and `|k| k(N)` under `N -> k`) MUST fail closed (`None`) instead of guessing!
        for bad_call_src in [
            "pub type G[N] = Int where self == { let g = 0; let k = g; k(N) + k }",
            "pub type H[N] = Int where self == ((|k| k(N))(1))",
        ] {
            let p = parse(bad_call_src).unwrap();
            let Item::TypeAlias(ta) = &p.items[0] else { panic!() };
            assert!(
                instantiate_alias_predicate(ta, &[mk_arg("k", ta.span)]).is_none(),
                "colliding callee binder must fail closed (None) for: {}",
                bad_call_src
            );
        }

        // 8. Alpha-renaming MUST also update dependent `TypeExpr` occurrences (`At[k]` -> `At[fresh]`)!
        let p8 = parse("pub type Q[N] = Int where forall k Int { exists y At[k] { y == k && self == N } }").unwrap();
        let Item::TypeAlias(ta8) = &p8.items[0] else { panic!() };
        let inst8 = instantiate_alias_predicate(ta8, &[mk_arg("k", ta8.span)]).unwrap();
        let ExprKind::Quantifier { var: k_fresh, body: q_body, .. } = &inst8.kind else { panic!() };
        assert_ne!(k_fresh, "k", "outer quantifier binder k must be alpha-renamed");
        let ExprKind::Quantifier { var_ty: Some(y_ty), body: inner_body, .. } = &q_body.kind else { panic!() };
        assert!(
            matches!(
                y_ty.as_ref(),
                TypeExpr::Named { name, args, .. }
                    if name == "At"
                    && matches!(args.as_slice(), [TypeExpr::Named { name: arg_n, args: a2, .. }] if a2.is_empty() && arg_n == k_fresh)
            ),
            "dependent `At[k]` MUST rename to `At[{}]`, got {:?}",
            k_fresh,
            y_ty
        );
        assert!(matches!(
            &inner_body.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Binary { right: r1, .. } if matches!(&r1.kind, ExprKind::Ident(s) if s == k_fresh))
                && matches!(&right.kind, ExprKind::Binary { right: r2, .. } if matches!(&r2.kind, ExprKind::Ident(s) if s == "k"))
        ));

        // 9. `forall k Int { exists y At[N] { y == self } }` under `N -> k` MUST rename `k` AND
        //    substitute `At[N]` -> `At[k]` in `TypeExpr` positions!
        let p9 = parse("pub type QN[N] = Int where forall k Int { exists y At[N] { y == self } }").unwrap();
        let Item::TypeAlias(ta9) = &p9.items[0] else { panic!() };
        let inst9 = instantiate_alias_predicate(ta9, &[mk_arg("k", ta9.span)]).unwrap();
        let ExprKind::Quantifier { var: k9, body: b9, .. } = &inst9.kind else { panic!() };
        assert_ne!(k9, "k", "outer binder k must be alpha-renamed");
        let ExprKind::Quantifier { var_ty: Some(y_ty9), .. } = &b9.kind else { panic!() };
        assert!(
            matches!(
                y_ty9.as_ref(),
                TypeExpr::Named { name, args, .. }
                    if name == "At"
                    && matches!(args.as_slice(), [TypeExpr::Named { name: arg_n, args: a2, .. }] if a2.is_empty() && arg_n == "k")
            ),
            "dependent `At[N]` MUST substitute to `At[k]`, got {:?}",
            y_ty9
        );
    }

    #[test]
    fn comptime_is_subtype_unwraps_generic_alias_chains_and_predicates() {
        let mut prog = parse(
            r#"
pub alias Id[T] = T
pub alias Positive = Int where self > 0
pub alias SmallPos = Int where self >= 1 && self <= 10

pub fn check_sub() (Bool, Bool, Bool, Bool) {
    let a = comptime { is_subtype[Id[Int], Id[Positive]]() }
    let b = comptime { is_subtype[Id[Positive], Id[Int]]() }
    let c = comptime { is_subtype[Id[SmallPos], Id[Positive]]() }
    let d = comptime { is_subtype[Id[Positive], Id[SmallPos]]() }
    (a, b, c, d)
}
"#,
        )
        .expect("parse is_subtype test");
        expand_comptime_and_macros(&mut prog).expect("expand comptime");
        let Item::Fn(f) = prog.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "check_sub")).unwrap() else {
            unreachable!();
        };
        let bools: Vec<bool> = f
            .body
            .stmts
            .iter()
            .map(|s| match s {
                Stmt::Let { value: Expr { kind: ExprKind::Bool(b), .. }, .. } => *b,
                other => panic!("expected folded Bool let, got {:?}", other),
            })
            .collect();
        assert_eq!(bools, vec![false, true, true, false]);

        // Distinct nominal types MUST NOT be unwrapped by `is_subtype`!
        let mut prog_distinct = parse(
            r#"
pub alias Id[T] = T
pub type UserId = Int
pub type OrderId = Int
pub alias PosUserId = UserId where self > 0

pub fn check_distinct() (Bool, Bool, Bool, Bool, Bool) {
    let a = comptime { is_subtype[UserId, Id[OrderId]]() }
    let b = comptime { is_subtype[UserId, Id[UserId]]() }
    let c = comptime { is_subtype[UserId, Int]() }
    let d = comptime { is_subtype[PosUserId, UserId]() }
    let e = comptime { is_subtype[UserId, PosUserId]() }
    (a, b, c, d, e)
}
"#,
        )
        .expect("parse distinct is_subtype test");
        expand_comptime_and_macros(&mut prog_distinct).expect("expand distinct comptime");
        let Item::Fn(fd) = prog_distinct
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == "check_distinct"))
            .unwrap()
        else {
            unreachable!();
        };
        let dbools: Vec<bool> = fd
            .body
            .stmts
            .iter()
            .map(|s| match s {
                Stmt::Let { value: Expr { kind: ExprKind::Bool(b), .. }, .. } => *b,
                other => panic!("expected folded Bool let, got {:?}", other),
            })
            .collect();
        assert_eq!(dbools, vec![false, true, false, true, false]);
    }

    #[test]
    fn instantiate_alias_predicate_preserves_versioned_type_args() {
        let p = parse("pub type A[T] = T where valid[T](self)").expect("parse A[T]");
        let Item::TypeAlias(ta) = &p.items[0] else { panic!() };
        let order_v1 = TypeExpr::Named {
            name: "Order".into(),
            version: Some("v1".into()),
            args: vec![],
            span: ta.span,
        };
        let inst = instantiate_alias_predicate(ta, &[order_v1.clone()])
            .expect("versioned TypeExpr arg must substitute cleanly into GenericInst.type_args");
        let ExprKind::Call { callee, .. } = &inst.kind else {
            panic!("expected Call, got {:?}", inst.kind);
        };
        let ExprKind::GenericInst { type_args, .. } = &callee.kind else {
            panic!("expected GenericInst callee, got {:?}", callee.kind);
        };
        assert_eq!(type_args, &[order_v1]);
    }

    #[test]
    fn def222_target_cfg_from_target_str_arm32_and_keel_matrix() {
        let cases = [
            // 32-bit ARM / Cortex-M embedded targets (DEF-222)
            ("thumbv7em-none-eabi", "freestanding", "arm", "none", 32),
            ("thumbv7m-none-eabi", "freestanding", "arm", "none", 32),
            ("thumbv6m-none-eabi", "freestanding", "arm", "none", 32),
            ("cortex-m4", "freestanding", "arm", "none", 32),
            ("cortex-m0", "freestanding", "arm", "none", 32),
            ("cortex-m7", "freestanding", "arm", "none", 32),
            ("armv7em", "freestanding", "arm", "none", 32),
            ("armv7em-none-eabihf", "freestanding", "arm", "none", 32),
            ("arm-none-eabi", "freestanding", "arm", "none", 32),
            ("stm32f4", "freestanding", "arm", "none", 32),
            ("rp2040", "freestanding", "arm", "none", 32),
            // 32-bit ARM Linux targets
            ("arm-unknown-linux-gnueabihf", "linux", "arm", "unix", 32),
            ("armv7-unknown-linux-gnueabihf", "linux", "arm", "unix", 32),
            ("linux-arm", "linux", "arm", "unix", 32),
            // Other Keel / embedded / hosted targets
            ("riscv32-unknown-none-elf", "freestanding", "riscv32", "none", 32),
            ("esp32c3", "freestanding", "riscv32", "none", 32),
            ("riscv64-freestanding", "freestanding", "riscv64", "none", 64),
            ("aarch64-freestanding", "freestanding", "aarch64", "none", 64),
            ("x86_64-linux", "linux", "x86_64", "unix", 64),
            ("aarch64-macos", "macos", "aarch64", "unix", 64),
            ("arm64-apple-darwin", "macos", "aarch64", "unix", 64),
            ("linux-arm64", "linux", "aarch64", "unix", 64),
            ("x86_64-windows", "windows", "x86_64", "windows", 64),
            ("wasm32", "wasm32", "wasm32", "wasm", 32),
        ];
        for (spec, exp_os, exp_arch, exp_family, exp_pw) in cases {
            let cfg = TargetCfg::from_target_str(spec);
            assert_eq!(
                (cfg.os.as_str(), cfg.arch.as_str(), cfg.family.as_str(), cfg.pointer_width),
                (exp_os, exp_arch, exp_family, exp_pw),
                "DEF-222 mismatch for target `{spec}`: got {cfg:?}"
            );
        }

        // Verify LayoutEngine computes `USize.type.size == 4` for thumbv7em-none-eabi & cortex-m4
        // and `8` for aarch64-freestanding & arm64-apple-darwin.
        let prog = parse("pub const X Int = USize.type.size").expect("parse");
        for (spec, exp_usize_bytes) in [
            ("thumbv7em-none-eabi", 4usize),
            ("cortex-m4", 4usize),
            ("arm-unknown-linux-gnueabihf", 4usize),
            ("riscv32-unknown-none-elf", 4usize),
            ("aarch64-freestanding", 8usize),
            ("arm64-apple-darwin", 8usize),
        ] {
            let mut p = prog.clone();
            p.target_cfg = TargetCfg::from_target_str(spec);
            let eng = LayoutEngine::from_program(&p);
            let (usize_bytes, usize_align) = eng.size_and_align(&TypeExpr::Named {
                name: "USize".into(),
                version: None,
                args: vec![],
                span: Span::new(0, 0, 0, 0),
            });
            assert_eq!(
                (usize_bytes, usize_align),
                (exp_usize_bytes, exp_usize_bytes),
                "DEF-222: expected USize.type.size/align == {exp_usize_bytes} for `{spec}`, got ({usize_bytes}, {usize_align})"
            );
        }

        // Verify `@target(arch = "arm")` and `@target(target_pointer_width = 32)` validate & filter cleanly.
        let arm_src = r#"
@target(os = "freestanding", arch = "arm", target_pointer_width = 32)
pub fn only_arm32() Int { 1 }

@target(target_pointer_width = 64)
pub fn only_64() Int { 2 }
"#;
        set_active_target_cfg(Some(TargetCfg::from_target_str("thumbv7em-none-eabi")));
        let mut p_arm = parse(arm_src).expect("parse arm32 target cfg");
        let check_res = eval_cfg_attrs_checked(&mut p_arm);
        set_active_target_cfg(None);
        check_res.expect("arm32 @target must validate");
        let kept: Vec<&str> = p_arm
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) => Some(f.name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(kept, vec!["only_arm32"]);
    }
}
