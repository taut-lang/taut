//! Canonical `std.prelude` single source of truth (`std/prelude/prelude.taut`).
//!
//! Replaces all scattered hardcoded Rust prelude/derive string injections (`derive.rs`,
//! `ctx_init.rs`, `checker/mod.rs`, `lower_interfaces/mod.rs`) with a single process-cached
//! (`OnceLock`) parse of `std/prelude/prelude.taut`.
//!
//! Zero OS/IO dependencies, zero runtime functions, and zero cold-verify overhead:
//! declarations (`NonNegative`, core traits, `Span[T]`) are indexed directly without
//! inflating `Program.items`, while `@derive_impl` comptime generators are invoked on demand
//! only when a `record` or `enum` actually requests an unexpanded prelude derive.

use crate::ast::*;
use crate::node_id::NodeId;
use crate::span::Span;
use crate::{AstMutVisitor, walk_expr_mut, walk_item_mut, walk_stmt_mut};
use std::collections::BTreeSet;
use std::sync::OnceLock;

struct ClearNodeIds;

impl AstMutVisitor for ClearNodeIds {
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if let Stmt::Assign { id, .. } = stmt {
            *id = NodeId::DUMMY;
        }
        walk_stmt_mut(self, stmt);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        expr.id = NodeId::DUMMY;
        walk_expr_mut(self, expr);
    }
}

fn clear_program_node_ids(prog: &mut Program) {
    let mut cleaner = ClearNodeIds;
    for item in &mut prog.items {
        walk_item_mut(&mut cleaner, item);
    }
    for item in &mut prog.comptime_items {
        walk_item_mut(&mut cleaner, item);
    }
    prog.node_provenance.clear();
}

/// Embedded canonical source of `std/prelude/prelude.taut`.
pub const STD_PRELUDE_SRC: &str = include_str!("../../../std/prelude/prelude.taut");

/// Embedded canonical source of `std/core/ops.taut` (single source of truth for primitive trait impls).
pub const STD_CORE_OPS_SRC: &str = include_str!("../../../std/core/ops.taut");

/// Process-global parsed AST of `std/prelude/prelude.taut` (parsed once, ~0.1 ms total).
/// All cached `NodeId`s are cleared to `NodeId::DUMMY` so cloned prelude AST nodes can never
/// collide with a user program's `VerifiedHir` / `ProofSet` `NodeId` space.
pub fn std_prelude_program() -> &'static Program {
    static PRELUDE: OnceLock<Program> = OnceLock::new();
    PRELUDE.get_or_init(|| {
        let mut prog = crate::parser::parse_with_file_id(STD_PRELUDE_SRC, 0)
            .expect("embedded std/prelude/prelude.taut must parse cleanly");
        clear_program_node_ids(&mut prog);
        prog
    })
}

/// Returns `true` iff `name` is a built-in primitive or core value type whose canonical trait impls
/// live in `std/core/ops.taut` (zero hardcoded trait whitelists in verifier/lowering).
fn is_ops_prim_target(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "ISize"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "USize"
            | "Byte"
            | "Float"
            | "Float32"
            | "Float64"
            | "Bool"
            | "Text"
            | "Bytes"
            | "Ptr"
            | "MutPtr"
            | "CVoid"
    )
}

fn expand_ops_primitive_impls_for_ptr_width(ptr_width_bits: u8) -> Vec<ImplDecl> {
    let synth_cfg = if ptr_width_bits == 32 {
        crate::TargetCfg::from_target_str("wasm32")
    } else {
        crate::TargetCfg::from_target_str("linux-x86_64")
    };
    let prev_cfg = crate::swap_active_target_cfg(Some(synth_cfg));
    let parse_res = crate::parser::parse_with_file_id(STD_CORE_OPS_SRC, 0);
    let expand_res = parse_res.and_then(|mut prog| {
        crate::comptime::expand_comptime_and_macros(&mut prog).map_err(|message| {
            crate::ParseError {
                message,
                span: crate::Span::default(),
            }
        })?;
        Ok(prog)
    });
    crate::set_active_target_cfg(prev_cfg);
    let mut prog = expand_res.expect("embedded std/core/ops.taut must parse and expand cleanly");
    clear_program_node_ids(&mut prog);
    let mut out = Vec::new();
    for item in prog.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_some()
            && let TypeExpr::Named { ref name, .. } = imp.target_ty
            && is_ops_prim_target(name)
        {
            out.push(imp);
        }
    }
    out
}

/// Process-global expanded primitive trait `impl` declarations extracted directly from
/// `std/core/ops.taut` for an explicit target pointer width (`32` or `64`).
pub fn prelude_primitive_impl_decls_for_ptr_width(ptr_width_bits: u8) -> &'static [ImplDecl] {
    thread_local! {
        static IN_INIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    if IN_INIT.with(|c| c.get()) {
        return &[];
    }
    static PRIM_IMPLS_64: OnceLock<Vec<ImplDecl>> = OnceLock::new();
    static PRIM_IMPLS_32: OnceLock<Vec<ImplDecl>> = OnceLock::new();
    let slot = if ptr_width_bits == 32 {
        &PRIM_IMPLS_32
    } else {
        &PRIM_IMPLS_64
    };
    slot.get_or_init(|| {
        IN_INIT.with(|c| c.set(true));
        let out = expand_ops_primitive_impls_for_ptr_width(ptr_width_bits);
        IN_INIT.with(|c| c.set(false));
        out
    })
}

/// Process-global expanded primitive trait `impl` declarations extracted directly from
/// `std/core/ops.taut` for the currently active target pointer width.
pub fn prelude_primitive_impl_decls() -> &'static [ImplDecl] {
    let pw: u8 = if crate::active_target_cfg().pointer_width == 32 {
        32
    } else {
        64
    };
    prelude_primitive_impl_decls_for_ptr_width(pw)
}

/// All parsed top-level items declared in `std/prelude/prelude.taut`.
pub fn prelude_items() -> &'static [Item] {
    &std_prelude_program().items
}

/// Comptime functions (`@derive_impl` generators and private helpers) from `std/prelude/prelude.taut`.
pub fn prelude_comptime_items() -> Vec<Item> {
    prelude_items()
        .iter()
        .filter(|it| matches!(it, Item::Fn(f) if f.is_comptime))
        .cloned()
        .collect()
}

/// All public type/trait/alias names declared in `std/prelude/prelude.taut`.
pub fn prelude_type_names() -> &'static BTreeSet<String> {
    static NAMES: OnceLock<BTreeSet<String>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let mut out = BTreeSet::new();
        for item in prelude_items() {
            match item {
                Item::Interface(i) if i.is_pub => {
                    out.insert(i.name.clone());
                }
                Item::Record(r) if r.is_pub => {
                    out.insert(r.name.clone());
                }
                Item::TypeAlias(ta) if ta.is_pub => {
                    out.insert(ta.name.clone());
                }
                Item::Enum(e) if e.is_pub => {
                    out.insert(e.name.clone());
                }
                _ => {}
            }
        }
        out
    })
}

/// All `@derive_impl(<Trait>)` trait names provided by `std/prelude/prelude.taut`.
pub fn prelude_derive_names() -> &'static BTreeSet<String> {
    static DERIVES: OnceLock<BTreeSet<String>> = OnceLock::new();
    DERIVES.get_or_init(|| {
        let mut out = BTreeSet::new();
        for item in prelude_items() {
            if let Item::Fn(f) = item
                && f.is_comptime
            {
                for attr in &f.attrs {
                    if attr.name == "derive_impl" {
                        for arg in &attr.args {
                            if let ExprKind::Ident(n) | ExprKind::Str(n) = &arg.value.kind {
                                out.insert(n.clone());
                            }
                        }
                    }
                }
            }
        }
        out
    })
}

/// Looks up a public declaration in `std/prelude/prelude.taut` by name (for LSP hover/navigation).
pub fn prelude_item_by_name(name: &str) -> Option<&'static Item> {
    for item in prelude_items() {
        match item {
            Item::Interface(i) if i.is_pub && i.name == name => return Some(item),
            Item::Record(r) if r.is_pub && r.name == name => return Some(item),
            Item::TypeAlias(ta) if ta.is_pub && ta.name == name => return Some(item),
            Item::Enum(e) if e.is_pub && e.name == name => return Some(item),
            Item::Fn(f) if f.is_pub && f.name == name => return Some(item),
            _ => {}
        }
    }
    None
}

/// Returns the exact source `Span` inside `std/prelude/prelude.taut` for a prelude symbol.
pub fn prelude_item_span(name: &str) -> Option<Span> {
    match prelude_item_by_name(name)? {
        Item::Interface(i) => Some(i.span),
        Item::Record(r) => Some(r.span),
        Item::TypeAlias(ta) => Some(ta.span),
        Item::Enum(e) => Some(e.span),
        Item::Fn(f) => Some(f.span),
        _ => None,
    }
}

/// Returns `true` if `path` refers to the canonical `std/prelude/prelude.taut` source file.
pub fn is_prelude_source_path(path: &str) -> bool {
    let norm = path.replace('\\', "/");
    norm == "std/prelude/prelude.taut"
        || norm.ends_with("/std/prelude/prelude.taut")
        || norm == "std/prelude.taut"
}

/// Returns `true` if any top-level item in `program` opts out of implicit prelude resolution
/// via `@no_prelude`.
pub fn program_has_no_prelude(program: &Program) -> bool {
    let has_attr = |attrs: &[Attr]| attrs.iter().any(|a| a.name == "no_prelude");
    for item in &program.items {
        let matched = match item {
            Item::Fn(d) => has_attr(&d.attrs),
            Item::Record(d) => has_attr(&d.attrs),
            Item::Enum(d) => has_attr(&d.attrs),
            Item::Interface(d) => has_attr(&d.attrs),
            Item::Impl(d) => has_attr(&d.attrs),
            Item::TypeAlias(d) => has_attr(&d.attrs),
            Item::ExternFn(d) => has_attr(&d.attrs),
            Item::Const(d) => has_attr(&d.attrs),
            Item::Bitfield(d) => has_attr(&d.attrs),
            Item::Union(d) => has_attr(&d.attrs),
            Item::Macro(d) => has_attr(&d.attrs),
            Item::AttrDecl(d) => has_attr(&d.attrs),
            Item::Import { .. } | Item::ComptimeBlock(_) | Item::MacroCall { .. } => false,
        };
        if matched {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prelude_parses_cleanly_with_zero_runtime_fns_and_all_core_symbols() {
        let prog = std_prelude_program();
        let runtime_fns: Vec<&str> = prog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) if !f.is_comptime => Some(f.name.as_str()),
                Item::Impl(imp) => imp
                    .methods
                    .iter()
                    .find(|m| !m.is_comptime)
                    .map(|m| m.name.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            runtime_fns.is_empty(),
            "std/prelude/prelude.taut must remain zero-runtime-fn for zero cold-verify overhead, found: {:?}",
            runtime_fns
        );

        let types = prelude_type_names();
        for req in [
            "NonNegative",
            "Positive",
            "NonZero",
            "Finite",
            "UnitInterval",
            "Display",
            "PartialEq",
            "Eq",
            "PartialOrd",
            "Ord",
            "Hash",
            "Default",
            "Zero",
            "One",
            "Bounded",
            "Add",
            "Sub",
            "Mul",
            "Div",
            "Rem",
            "MatMul",
            "Neg",
            "Numeric",
            "Signed",
            "Integer",
            "SignedInt",
            "UnsignedInt",
            "Floating",
            "Bitwise",
            "Pod",
            "Error",
            "Index",
            "IndexMut",
            "From",
            "TryFrom",
            "Drop",
            "StateMachine",
            "Span",
        ] {
            assert!(
                types.contains(req),
                "std/prelude/prelude.taut missing required symbol `{}`",
                req
            );
            assert!(
                prelude_item_span(req).is_some(),
                "prelude_item_span missing `{}`",
                req
            );
        }

        let derives = prelude_derive_names();
        for req_d in [
            "PartialEq",
            "Eq",
            "PartialOrd",
            "Ord",
            "Hash",
            "Display",
            "Default",
            "FromRepr",
            "Name",
            "EnumName",
        ] {
            assert!(
                derives.contains(req_d),
                "std/prelude/prelude.taut missing `@derive_impl({})`",
                req_d
            );
        }

        // Verify `std/core/ops.taut` primitive impls expand cleanly, cover `ISize`/`USize`,
        // and NEVER implement `Eq` or `Ord` for IEEE-754 float primitives.
        let prim_impls = prelude_primitive_impl_decls();
        let has_prim_impl = |iface: &str, ty: &str| {
            prim_impls.iter().any(|imp| {
                imp.interface
                    .as_ref()
                    .is_some_and(|i| i.display_name() == iface)
                    && imp.target_ty.display_name() == ty
            })
        };
        for ty in ["Int", "Int8", "Int16", "Int32", "Int64", "ISize"] {
            assert!(has_prim_impl("SignedInt", ty), "missing SignedInt for {ty}");
            assert!(has_prim_impl("Eq", ty), "missing Eq for {ty}");
            assert!(has_prim_impl("Ord", ty), "missing Ord for {ty}");
            assert!(has_prim_impl("Bitwise", ty), "missing Bitwise for {ty}");
            assert!(has_prim_impl("Pod", ty), "missing Pod for {ty}");
        }
        for ty in ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Byte"] {
            assert!(has_prim_impl("UnsignedInt", ty), "missing UnsignedInt for {ty}");
            assert!(has_prim_impl("Eq", ty), "missing Eq for {ty}");
            assert!(has_prim_impl("Ord", ty), "missing Ord for {ty}");
            assert!(has_prim_impl("Bitwise", ty), "missing Bitwise for {ty}");
            assert!(has_prim_impl("Pod", ty), "missing Pod for {ty}");
        }
        for ty in ["Float", "Float32", "Float64"] {
            assert!(has_prim_impl("PartialEq", ty), "missing PartialEq for {ty}");
            assert!(has_prim_impl("PartialOrd", ty), "missing PartialOrd for {ty}");
            assert!(has_prim_impl("Floating", ty), "missing Floating for {ty}");
            assert!(has_prim_impl("Pod", ty), "missing Pod for {ty}");
            assert!(!has_prim_impl("Eq", ty), "UNSOUND: {ty} must NOT implement Eq");
            assert!(!has_prim_impl("Ord", ty), "UNSOUND: {ty} must NOT implement Ord");
        }

        // Ensure zero ghost attr references remain inside std/prelude/prelude.taut.
        assert!(
            !STD_PRELUDE_SRC.contains("\"redact\""),
            "std/prelude/prelude.taut must not query undeclared ghost attr `redact`"
        );
    }

    #[test]
    fn no_prelude_opt_out_skips_implicit_derive_expansion() {
        let mut prog = crate::parse(
            r#"
@no_prelude
@derive(Eq, Ord)
pub record Isolated {
    pub x Int
}
"#,
        )
        .expect("parse @no_prelude record");
        assert!(program_has_no_prelude(&prog));
        crate::expand_program(&mut prog).expect("expand @no_prelude");
        let generated_impls = prog
            .items
            .iter()
            .filter(|it| matches!(it, Item::Impl(_)))
            .count();
        assert_eq!(
            generated_impls, 0,
            "@no_prelude must suppress automatic prelude @derive expansion"
        );
    }
}
