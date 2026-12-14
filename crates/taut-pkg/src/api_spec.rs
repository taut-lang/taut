//! Go-style Machine-Enforced Frozen Standard Library API & Formal Contract Spec (`D-70`).
//!
//! Extracts canonical, deterministic, AST-derived API specifications (zero fragile regex) from
//! `std/` packages, parses `api/taut*.txt`, `api/next/*.txt`, and `api/except.txt`, and builds
//! the `(pkg, symbol) -> introduced_version` index used for per-package `E0236` enforcement.

use crate::toolchain::TautVersion;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use taut_syntax::ast::*;
use taut_syntax::parser::parse_with_file_id;

/// Classification of a frozen public API entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ApiKind {
    Record,
    Enum,
    Trait,
    DistinctType,
    TypeAlias,
    Const,
    Fn,
    Method,
    Impl,
    Attr,
    Macro,
    Bitfield,
    Union,
}

impl ApiKind {
    pub fn as_str(self) -> &'static str {
        match self {
            ApiKind::Record => "record",
            ApiKind::Enum => "enum",
            ApiKind::Trait => "trait",
            ApiKind::DistinctType => "distinct type",
            ApiKind::TypeAlias => "type",
            ApiKind::Const => "const",
            ApiKind::Fn => "fn",
            ApiKind::Method => "method",
            ApiKind::Impl => "impl",
            ApiKind::Attr => "attr",
            ApiKind::Macro => "macro",
            ApiKind::Bitfield => "bitfield",
            ApiKind::Union => "union",
        }
    }
}

/// Behavioral / memory / purity guarantees attached to a function or method.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ApiGuarantees {
    pub is_pure: bool,
    pub is_async: bool,
    pub is_unsafe: bool,
    pub no_heap: bool,
    pub no_cow: bool,
}

/// Canonical parameter entry in a function/method/trait-method signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiParam {
    pub name: String,
    pub ty: String,
    pub is_inout: bool,
    pub is_variadic: bool,
    pub where_pred: Option<String>,
}

/// Canonical exposed field in a public record or union.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiRecordField {
    pub name: String,
    pub ty: String,
    pub predicate: Option<String>,
}

/// Canonical variant in a public enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiEnumVariant {
    pub name: String,
    pub payload_tys: Vec<String>,
}

/// Canonical method signature inside a `trait`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiTraitMethod {
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<ApiParam>,
    pub ret_ty: String,
    pub guarantees: ApiGuarantees,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub has_default: bool,
}

/// Structured payload of a single API entry (used for Liskov & compatibility diffing).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ApiDetails {
    Record {
        type_params: Vec<String>,
        is_linear: bool,
        is_ghost: bool,
        repr: Option<String>,
        is_packed: bool,
        is_thread_local: bool,
        /// `None` => `(opaque)`; `Some(fields)` => `{ pub f Ty, ... }`.
        exposed_fields: Option<Vec<ApiRecordField>>,
        where_clauses: Vec<String>,
    },
    Enum {
        type_params: Vec<String>,
        repr: Option<String>,
        variants: Vec<ApiEnumVariant>,
    },
    Trait {
        type_params: Vec<String>,
        supertraits: Vec<String>,
        assoc_types: Vec<String>,
        methods: Vec<ApiTraitMethod>,
    },
    TypeAlias {
        is_distinct: bool,
        type_params: Vec<String>,
        derives: Vec<String>,
        base_ty: String,
        where_pred: Option<String>,
    },
    Const {
        ty: String,
    },
    Callable {
        /// `None` for top-level `fn`, `Some(recv)` for `method (Recv)`.
        receiver: Option<String>,
        type_params: Vec<String>,
        params: Vec<ApiParam>,
        ret_ty: String,
        guarantees: ApiGuarantees,
        requires: Vec<String>,
        ensures: Vec<String>,
    },
    Impl {
        trait_name: String,
        target_ty: String,
    },
    Attr {
        params: Vec<ApiParam>,
    },
    Macro {
        params: Vec<String>,
    },
    Bitfield {
        backing_ty: String,
        fields: Vec<(String, u32)>,
    },
    Union {
        fields: Vec<ApiRecordField>,
    },
}

/// Canonical unique identity key of an API entry.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ApiKey {
    pub pkg: String,
    pub kind: ApiKind,
    /// Base receiver name (without generic args) for `Method`, `None` otherwise.
    pub recv_base: Option<String>,
    pub name: String,
    /// Disambiguator for overloaded functions/methods: canonical parameter type signature.
    pub overload_sig: String,
}

/// Single parsed or extracted API declaration line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiEntry {
    pub pkg: String,
    pub kind: ApiKind,
    pub name: String,
    pub key: ApiKey,
    pub details: ApiDetails,
    pub canonical_line: String,
    /// Optional trailing `#<pr-or-decision>` annotation (e.g. `#D-70`, `#260`).
    pub tag: Option<String>,
}

/// Full deterministic API specification extracted from a `std/` tree or parsed from `api/*.txt`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ApiSpec {
    pub entries: Vec<ApiEntry>,
}

impl ApiSpec {
    pub fn render(&self) -> String {
        let mut out = String::new();
        for e in &self.entries {
            out.push_str(&e.canonical_line);
            if let Some(ref tag) = e.tag {
                out.push_str(" #");
                out.push_str(tag);
            }
            out.push('\n');
        }
        out
    }

    pub fn by_key(&self) -> BTreeMap<ApiKey, &ApiEntry> {
        let mut map = BTreeMap::new();
        for e in &self.entries {
            map.insert(e.key.clone(), e);
        }
        map
    }
}

/// Loaded frozen `api/` directory (`taut*.txt` + `next/*.txt` + `except.txt`).
#[derive(Debug, Clone, Default)]
pub struct ApiBaseline {
    /// Frozen release files sorted by ascending version.
    pub versioned_files: Vec<(TautVersion, PathBuf, Vec<ApiEntry>)>,
    /// Unreleased staged files under `api/next/*.txt`.
    pub next_files: Vec<(PathBuf, Vec<ApiEntry>)>,
    /// Explicit exempted canonical lines / keys from `api/except.txt`.
    pub exceptions: BTreeSet<String>,
    pub exception_keys: BTreeSet<ApiKey>,
    /// Effective baseline entries (`taut*.txt` + `next/*.txt` minus `except.txt`),
    /// where newer versions override older versions for the same `ApiKey`.
    pub effective: BTreeMap<ApiKey, ApiEntry>,
    /// Index mapping `(pkg, symbol_or_type_dot_method) -> earliest TautVersion`.
    pub version_index: StdApiVersionIndex,
}

/// Maps stdlib symbols to the earliest `TautVersion` in which they were introduced.
#[derive(Debug, Clone, Default)]
pub struct StdApiVersionIndex {
    /// `(pkg, sym_name)` -> earliest version (e.g. `("std.core", "clamp_non_neg") -> 0.6`).
    /// For methods, also records `(pkg, "Type.method") -> version` and `(pkg, "Type") -> version`.
    pub symbols: BTreeMap<(String, String), TautVersion>,
    /// Earliest version any file in `api/` knows about.
    pub min_version: Option<TautVersion>,
    /// Latest frozen version file in `api/`.
    pub max_version: Option<TautVersion>,
}

impl StdApiVersionIndex {
    pub fn record(&mut self, pkg: &str, sym: &str, ver: TautVersion) {
        let key = (pkg.to_string(), sym.to_string());
        self.symbols
            .entry(key)
            .and_modify(|cur| {
                if ver < *cur {
                    *cur = ver;
                }
            })
            .or_insert(ver);
        self.min_version = Some(match self.min_version {
            Some(cur) => cur.min(ver),
            None => ver,
        });
        self.max_version = Some(match self.max_version {
            Some(cur) => cur.max(ver),
            None => ver,
        });
    }

    pub fn introduced_in(&self, pkg: &str, sym: &str) -> Option<TautVersion> {
        self.symbols.get(&(pkg.to_string(), sym.to_string())).copied()
    }
}

// =========================================================================
// Canonical AST Type & Expression Formatting (Zero-Regex)
// =========================================================================

fn collect_file_import_aliases(items: &[Item]) -> BTreeMap<String, String> {
    let mut aliases = BTreeMap::new();
    for item in items {
        if let Item::Import {
            path, alias, kind, ..
        } = item
        {
            match kind {
                Some(ImportKind::Package(segs)) => {
                    let full = segs.join(".");
                    let ns = alias
                        .clone()
                        .or_else(|| segs.last().cloned())
                        .unwrap_or_else(|| full.clone());
                    aliases.insert(ns, full);
                }
                Some(ImportKind::FilePath(p)) => {
                    if let Some(a) = alias {
                        aliases.insert(a.clone(), p.clone());
                    }
                }
                None if !path.is_empty() => {
                    if let Some(a) = alias {
                        aliases.insert(a.clone(), path.clone());
                    }
                }
                _ => {}
            }
        }
    }
    aliases
}

fn canonicalize_type_name(name: &str, aliases: &BTreeMap<String, String>) -> String {
    if let Some((prefix, rest)) = name.split_once('.') {
        if let Some(full_pkg) = aliases.get(prefix) {
            return format!("{}.{}", full_pkg, rest);
        }
    }
    name.to_string()
}

pub fn format_type_canon(ty: &TypeExpr, aliases: &BTreeMap<String, String>) -> String {
    if let Some((k, v)) = ty.as_named_arg() {
        return format!("{} = {}", k, format_type_canon(v, aliases));
    }
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            ..
        } => {
            let mut out = canonicalize_type_name(name, aliases);
            if let Some(v) = version {
                out.push('@');
                out.push_str(v);
            }
            if !args.is_empty() {
                out.push('[');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format_type_canon(a, aliases));
                }
                out.push(']');
            }
            out
        }
        TypeExpr::Dyn {
            interface, args, ..
        } => {
            let mut out = format!("dyn {}", canonicalize_type_name(interface, aliases));
            if !args.is_empty() {
                out.push('[');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format_type_canon(a, aliases));
                }
                out.push(']');
            }
            out
        }
        TypeExpr::Tuple(elems, _) => {
            let parts: Vec<String> = elems.iter().map(|e| format_type_canon(e, aliases)).collect();
            format!("({})", parts.join(", "))
        }
        TypeExpr::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            let parts: Vec<String> = params
                .iter()
                .map(|e| format_type_canon(e, aliases))
                .collect();
            let mut out = match ret {
                Some(r) => format!("fn({}) {}", parts.join(", "), format_type_canon(r, aliases)),
                None => format!("fn({})", parts.join(", ")),
            };
            if !effects.is_empty() {
                out.push_str(" / ");
                out.push_str(&effects.join(", "));
            }
            out
        }
        TypeExpr::Array { elem, len, .. } => {
            format!("[{}; {}]", format_type_canon(elem, aliases), len)
        }
    }
}

fn binop_prec(op: BinOp) -> u8 {
    match op {
        BinOp::Implies => 1,
        BinOp::Or => 2,
        BinOp::And => 3,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 4,
        BinOp::BitOr => 5,
        BinOp::BitXor => 6,
        BinOp::BitAnd => 7,
        BinOp::Shl | BinOp::Shr => 8,
        BinOp::Add | BinOp::Sub | BinOp::Concat => 9,
        BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::MatMul => 10,
    }
}

pub fn format_expr_canon(expr: &Expr, aliases: &BTreeMap<String, String>) -> String {
    format_expr_prec(expr, aliases, 0)
}

fn format_expr_prec(expr: &Expr, aliases: &BTreeMap<String, String>, parent_prec: u8) -> String {
    match &expr.kind {
        ExprKind::Int(v) => v.to_string(),
        ExprKind::Float(v) => {
            let s = format!("{}", v);
            if s.contains('.') || s.contains('e') || s.contains('E') {
                s
            } else {
                format!("{}.0", s)
            }
        }
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::CStr(bs) => format!("c{:?}", String::from_utf8_lossy(bs)),
        ExprKind::ByteStr(bs) => format!("b{:?}", String::from_utf8_lossy(bs)),
        ExprKind::Ident(id) => id.clone(),
        ExprKind::UnitValue { value, unit } => format!("{} {}", value, unit),
        ExprKind::Unary { op, expr: inner } => {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~",
            };
            format!("{}{}", sym, format_expr_prec(inner, aliases, 11))
        }
        ExprKind::Binary { op, left, right } => {
            let p = binop_prec(*op);
            let ls = format_expr_prec(left, aliases, p);
            let rs = format_expr_prec(right, aliases, p + 1);
            let body = format!("{} {} {}", ls, op.symbol(), rs);
            if p < parent_prec {
                format!("({})", body)
            } else {
                body
            }
        }
        ExprKind::Call { callee, args } => {
            let c = format_expr_prec(callee, aliases, 12);
            let a: Vec<String> = args
                .iter()
                .map(|arg| {
                    let v = format_expr_prec(&arg.value, aliases, 0);
                    match &arg.name {
                        Some(k) => format!("{} = {}", k, v),
                        None => v,
                    }
                })
                .collect();
            format!("{}({})", c, a.join(", "))
        }
        ExprKind::GenericInst {
            expr: inner,
            type_args,
        } => {
            let base = format_expr_prec(inner, aliases, 12);
            let ts: Vec<String> = type_args
                .iter()
                .map(|t| format_type_canon(t, aliases))
                .collect();
            format!("{}[{}]", base, ts.join(", "))
        }
        ExprKind::Field { target, field } => {
            let t = format_expr_prec(target, aliases, 12);
            if let ExprKind::Ident(id) = &target.kind {
                if let Some(full) = aliases.get(id) {
                    return format!("{}.{}", full, field);
                }
            }
            format!("{}.{}", t, field)
        }
        ExprKind::TupleIndex { target, index } => {
            format!("{}.{}", format_expr_prec(target, aliases, 12), index)
        }
        ExprKind::Index { target, index } => {
            format!(
                "{}[{}]",
                format_expr_prec(target, aliases, 12),
                format_expr_prec(index, aliases, 0)
            )
        }
        ExprKind::Old(inner) => format!("old({})", format_expr_prec(inner, aliases, 0)),
        ExprKind::Try(inner) => format!("{}?", format_expr_prec(inner, aliases, 12)),
        ExprKind::Await(inner) => format!("await {}", format_expr_prec(inner, aliases, 11)),
        ExprKind::Range { start, end } => format!(
            "{}..{}",
            format_expr_prec(start, aliases, 10),
            format_expr_prec(end, aliases, 10)
        ),
        ExprKind::Tuple(es) => {
            let ps: Vec<String> = es.iter().map(|e| format_expr_prec(e, aliases, 0)).collect();
            format!("({})", ps.join(", "))
        }
        ExprKind::List(es) => {
            let ps: Vec<String> = es.iter().map(|e| format_expr_prec(e, aliases, 0)).collect();
            format!("[{}]", ps.join(", "))
        }
        ExprKind::ArrayRepeat { value, len } => {
            format!("[{}; {}]", format_expr_prec(value, aliases, 0), len)
        }
        ExprKind::Cast { expr: inner, ty } => {
            let body = format!(
                "{} as {}",
                format_expr_prec(inner, aliases, 11),
                format_type_canon(ty, aliases)
            );
            if 11 < parent_prec {
                format!("({})", body)
            } else {
                body
            }
        }
        ExprKind::TryCast { expr: inner, ty } => {
            format!(
                "{} as? {}",
                format_expr_prec(inner, aliases, 11),
                format_type_canon(ty, aliases)
            )
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            lo,
            hi,
            body,
            ..
        } => {
            let kw = if *is_forall { "forall" } else { "exists" };
            if let Some(vt) = var_ty {
                format!(
                    "{} {} {}: {}",
                    kw,
                    var,
                    format_type_canon(vt, aliases),
                    format_expr_prec(body, aliases, 0)
                )
            } else {
                format!(
                    "{} {} in {}..{}: {}",
                    kw,
                    var,
                    format_expr_prec(lo, aliases, 0),
                    format_expr_prec(hi, aliases, 0),
                    format_expr_prec(body, aliases, 0)
                )
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = format_expr_prec(cond, aliases, 0);
            let t = then_block
                .tail
                .as_ref()
                .map(|e| format_expr_prec(e, aliases, 0))
                .unwrap_or_else(|| "...".to_string());
            if let Some(eb) = else_branch {
                format!(
                    "if {} {{ {} }} else {{ {} }}",
                    c,
                    t,
                    format_expr_prec(eb, aliases, 0)
                )
            } else {
                format!("if {} {{ {} }}", c, t)
            }
        }
        ExprKind::Block(b) => {
            if b.stmts.is_empty() {
                if let Some(tail) = &b.tail {
                    return format_expr_prec(tail, aliases, parent_prec);
                }
            }
            "{ ... }".to_string()
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{} = {}", k, format_expr_prec(v, aliases, 0)))
                .collect();
            format!("{} {{ {} }}", canonicalize_type_name(name, aliases), fs.join(", "))
        }
        _ => "<expr>".to_string(),
    }
}

// =========================================================================
// Attribute Normalization & Extraction
// =========================================================================

fn extract_guarantees(
    attrs: &[Attr],
    is_pure: bool,
    is_async: bool,
    is_unsafe: bool,
) -> ApiGuarantees {
    let mut no_heap = false;
    let mut no_cow = false;
    for a in attrs {
        match a.name.as_str() {
            "mem.no_heap" | "no_heap" | "std.mem.no_heap" => no_heap = true,
            "mem.no_cow" | "no_cow" | "std.mem.no_cow" => no_cow = true,
            _ => {}
        }
    }
    ApiGuarantees {
        is_pure,
        is_async,
        is_unsafe,
        no_heap,
        no_cow,
    }
}

fn extract_repr_attr(attrs: &[Attr], aliases: &BTreeMap<String, String>) -> Option<String> {
    for a in attrs {
        if matches!(a.name.as_str(), "ffi.repr" | "repr" | "std.ffi.repr") {
            if let Some(arg) = a.args.first() {
                return Some(format_expr_canon(&arg.value, aliases));
            }
        }
    }
    None
}

fn has_attr_any(attrs: &[Attr], names: &[&str]) -> bool {
    attrs.iter().any(|a| names.contains(&a.name.as_str()))
}

fn format_type_params_decl(
    tparams: &[String],
    bounds: &BTreeMap<String, Vec<String>>,
    aliases: &BTreeMap<String, String>,
) -> Vec<String> {
    tparams
        .iter()
        .map(|tp| {
            if let Some(bs) = bounds.get(tp) {
                let clean: Vec<String> = bs
                    .iter()
                    .filter(|b| b.as_str() != "__effect__")
                    .map(|b| canonicalize_type_name(b, aliases))
                    .collect();
                if bs.iter().any(|b| b == "__effect__") {
                    format!("effect {}", tp)
                } else if !clean.is_empty() {
                    format!("{}: {}", tp, clean.join(" + "))
                } else {
                    tp.clone()
                }
            } else {
                tp.clone()
            }
        })
        .collect()
}

fn extract_param(p: &ParamDecl, aliases: &BTreeMap<String, String>) -> ApiParam {
    ApiParam {
        name: p.name.clone(),
        ty: format_type_canon(&p.ty, aliases),
        is_inout: p.is_inout,
        is_variadic: p.is_variadic,
        where_pred: p
            .predicate
            .as_ref()
            .map(|e| format_expr_canon(e, aliases)),
    }
}

fn format_param(p: &ApiParam) -> String {
    let mut out = String::new();
    if p.is_inout {
        out.push_str("inout ");
    }
    if p.is_variadic {
        out.push_str("...");
    }
    out.push_str(&p.name);
    if !p.ty.is_empty() && !(p.name == "self" && p.ty == "Self") {
        out.push(' ');
        out.push_str(&p.ty);
    }
    if let Some(ref pred) = p.where_pred {
        out.push_str(" where ");
        out.push_str(pred);
    }
    out
}

fn overload_sig_from_params(params: &[ApiParam]) -> String {
    params
        .iter()
        .map(|p| {
            let mut s = String::new();
            if p.is_inout {
                s.push_str("inout ");
            }
            if p.is_variadic {
                s.push_str("...");
            }
            s.push_str(&p.ty);
            s
        })
        .collect::<Vec<_>>()
        .join(",")
}

pub(crate) fn base_type_name(ty_str: &str) -> String {
    ty_str
        .split('[')
        .next()
        .unwrap_or(ty_str)
        .trim()
        .to_string()
}

fn format_guarantees_suffix(g: &ApiGuarantees) -> String {
    let mut out = String::new();
    if g.is_pure {
        out.push_str(" pure");
    }
    if g.is_async {
        out.push_str(" async");
    }
    if g.is_unsafe {
        out.push_str(" unsafe");
    }
    if g.no_heap {
        out.push_str(" @mem.no_heap");
    }
    if g.no_cow {
        out.push_str(" @mem.no_cow");
    }
    out
}

/// Formats an `ApiEntry`'s canonical single-line Go-style API spec representation.
pub fn format_entry_line(pkg: &str, name: &str, details: &ApiDetails) -> String {
    match details {
        ApiDetails::Record {
            type_params,
            is_linear,
            is_ghost,
            repr,
            is_packed,
            is_thread_local,
            exposed_fields,
            where_clauses,
        } => {
            let mut s = format!("pkg {}, ", pkg);
            if *is_ghost {
                s.push_str("ghost ");
            }
            if *is_linear {
                s.push_str("linear ");
            }
            s.push_str("record ");
            s.push_str(name);
            if !type_params.is_empty() {
                s.push('[');
                s.push_str(&type_params.join(", "));
                s.push(']');
            }
            if let Some(r) = repr {
                s.push_str(&format!(" @ffi.repr({})", r));
            }
            if *is_packed {
                s.push_str(" @ffi.packed");
            }
            if *is_thread_local {
                s.push_str(" @mem.thread_local");
            }
            match exposed_fields {
                None => s.push_str(" (opaque)"),
                Some(fields) => {
                    s.push_str(" { ");
                    let parts: Vec<String> = fields
                        .iter()
                        .map(|f| {
                            let mut fs = format!("pub {} {}", f.name, f.ty);
                            if let Some(ref pred) = f.predicate {
                                fs.push_str(" where ");
                                fs.push_str(pred);
                            }
                            fs
                        })
                        .collect();
                    s.push_str(&parts.join(", "));
                    s.push_str(" }");
                }
            }
            for w in where_clauses {
                s.push_str(" where ");
                s.push_str(w);
            }
            s
        }
        ApiDetails::Enum {
            type_params,
            repr,
            variants,
        } => {
            let mut s = format!("pkg {}, enum {}", pkg, name);
            if !type_params.is_empty() {
                s.push('[');
                s.push_str(&type_params.join(", "));
                s.push(']');
            }
            if let Some(r) = repr {
                s.push_str(&format!(" @ffi.repr({})", r));
            }
            s.push_str(" { ");
            let parts: Vec<String> = variants
                .iter()
                .map(|v| {
                    if v.payload_tys.is_empty() {
                        v.name.clone()
                    } else {
                        format!("{}({})", v.name, v.payload_tys.join(", "))
                    }
                })
                .collect();
            s.push_str(&parts.join(", "));
            s.push_str(" }");
            s
        }
        ApiDetails::Trait {
            type_params,
            supertraits,
            assoc_types,
            methods,
        } => {
            let mut s = format!("pkg {}, trait {}", pkg, name);
            if !type_params.is_empty() {
                s.push('[');
                s.push_str(&type_params.join(", "));
                s.push(']');
            }
            if !supertraits.is_empty() {
                s.push_str(": ");
                s.push_str(&supertraits.join(" + "));
            }
            s.push_str(" { ");
            let mut members: Vec<String> = Vec::new();
            for at in assoc_types {
                members.push(format!("type {}", at));
            }
            for m in methods {
                let mut ms = String::from("fn ");
                ms.push_str(&m.name);
                if !m.type_params.is_empty() {
                    ms.push('[');
                    ms.push_str(&m.type_params.join(", "));
                    ms.push(']');
                }
                ms.push('(');
                let ps: Vec<String> = m.params.iter().map(format_param).collect();
                ms.push_str(&ps.join(", "));
                ms.push_str(") ");
                ms.push_str(&m.ret_ty);
                ms.push_str(&format_guarantees_suffix(&m.guarantees));
                for r in &m.requires {
                    ms.push_str(" requires ");
                    ms.push_str(r);
                }
                for e in &m.ensures {
                    ms.push_str(" ensures ");
                    ms.push_str(e);
                }
                if m.has_default {
                    ms.push_str(" = default");
                }
                members.push(ms);
            }
            s.push_str(&members.join("; "));
            s.push_str(" }");
            s
        }
        ApiDetails::TypeAlias {
            is_distinct,
            type_params,
            derives,
            base_ty,
            where_pred,
        } => {
            let kw = if *is_distinct { "distinct type" } else { "type" };
            let mut s = format!("pkg {}, {} {}", pkg, kw, name);
            if !type_params.is_empty() {
                s.push('[');
                s.push_str(&type_params.join(", "));
                s.push(']');
            }
            if !derives.is_empty() {
                s.push_str(&format!(" @derive({})", derives.join(", ")));
            }
            s.push_str(" = ");
            s.push_str(base_ty);
            if let Some(wp) = where_pred {
                s.push_str(" where ");
                s.push_str(wp);
            }
            s
        }
        ApiDetails::Const { ty } => format!("pkg {}, const {} {}", pkg, name, ty),
        ApiDetails::Callable {
            receiver,
            type_params,
            params,
            ret_ty,
            guarantees,
            requires,
            ensures,
        } => {
            let mut s = match receiver {
                Some(r) => format!("pkg {}, method ({}) {}", pkg, r, name),
                None => format!("pkg {}, fn {}", pkg, name),
            };
            if !type_params.is_empty() {
                s.push('[');
                s.push_str(&type_params.join(", "));
                s.push(']');
            }
            s.push('(');
            let ps: Vec<String> = params.iter().map(format_param).collect();
            s.push_str(&ps.join(", "));
            s.push_str(") ");
            s.push_str(ret_ty);
            s.push_str(&format_guarantees_suffix(guarantees));
            for r in requires {
                s.push_str(" requires ");
                s.push_str(r);
            }
            for e in ensures {
                s.push_str(" ensures ");
                s.push_str(e);
            }
            s
        }
        ApiDetails::Impl {
            trait_name,
            target_ty,
        } => format!("pkg {}, impl {} for {}", pkg, trait_name, target_ty),
        ApiDetails::Attr { params } => {
            let ps: Vec<String> = params.iter().map(format_param).collect();
            format!("pkg {}, attr {}({})", pkg, name, ps.join(", "))
        }
        ApiDetails::Macro { params } => {
            format!("pkg {}, macro {}({})", pkg, name, params.join(", "))
        }
        ApiDetails::Bitfield { backing_ty, fields } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(n, b)| format!("{}: {}", n, b))
                .collect();
            format!(
                "pkg {}, bitfield {} : {} {{ {} }}",
                pkg,
                name,
                backing_ty,
                fs.join(", ")
            )
        }
        ApiDetails::Union { fields } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|f| format!("pub {} {}", f.name, f.ty))
                .collect();
            format!("pkg {}, union {} {{ {} }}", pkg, name, fs.join(", "))
        }
    }
}

pub(crate) fn build_entry(pkg: &str, name: &str, details: ApiDetails, tag: Option<String>) -> ApiEntry {
    let kind = match &details {
        ApiDetails::Record { .. } => ApiKind::Record,
        ApiDetails::Enum { .. } => ApiKind::Enum,
        ApiDetails::Trait { .. } => ApiKind::Trait,
        ApiDetails::TypeAlias { is_distinct, .. } => {
            if *is_distinct {
                ApiKind::DistinctType
            } else {
                ApiKind::TypeAlias
            }
        }
        ApiDetails::Const { .. } => ApiKind::Const,
        ApiDetails::Callable { receiver, .. } => {
            if receiver.is_some() {
                ApiKind::Method
            } else {
                ApiKind::Fn
            }
        }
        ApiDetails::Impl { .. } => ApiKind::Impl,
        ApiDetails::Attr { .. } => ApiKind::Attr,
        ApiDetails::Macro { .. } => ApiKind::Macro,
        ApiDetails::Bitfield { .. } => ApiKind::Bitfield,
        ApiDetails::Union { .. } => ApiKind::Union,
    };
    let (recv_base, overload_sig) = match &details {
        ApiDetails::Callable {
            receiver, params, ..
        } => (
            receiver.as_deref().map(base_type_name),
            overload_sig_from_params(params),
        ),
        ApiDetails::Impl {
            trait_name,
            target_ty,
        } => (None, format!("{}::{}", trait_name, target_ty)),
        _ => (None, String::new()),
    };
    let canonical_line = format_entry_line(pkg, name, &details);
    ApiEntry {
        pkg: pkg.to_string(),
        kind,
        name: name.to_string(),
        key: ApiKey {
            pkg: pkg.to_string(),
            kind,
            recv_base,
            name: name.to_string(),
            overload_sig,
        },
        details,
        canonical_line,
        tag,
    }
}

/// Extracts all public API entries from a single parsed Taut source file belonging to `pkg`.
pub fn extract_file_api_entries(
    pkg: &str,
    src: &str,
    file_label: &str,
) -> Result<Vec<ApiEntry>, String> {
    let prog = parse_with_file_id(src, 1)
        .map_err(|e| format!("failed to parse `{}`: {}", file_label, e))?;
    Ok(extract_items_api_entries(pkg, &prog.items))
}

/// Extracts all public API entries from parsed AST `items` belonging to `pkg`.
pub fn extract_items_api_entries(pkg: &str, items: &[Item]) -> Vec<ApiEntry> {
    let aliases = collect_file_import_aliases(items);
    let mut entries = Vec::new();
    // Collect names of private types defined in this file so inherent methods on purely private
    // internal helper structs aren't mistakenly exported if marked `pub`.
    let mut private_types = BTreeSet::new();
    for item in items {
        match item {
            Item::Record(r) if !r.is_pub || r.is_pub_pkg => {
                private_types.insert(r.name.clone());
            }
            Item::Enum(e) if !e.is_pub || e.is_pub_pkg => {
                private_types.insert(e.name.clone());
            }
            Item::TypeAlias(t) if !t.is_pub || t.is_pub_pkg => {
                private_types.insert(t.name.clone());
            }
            _ => {}
        }
    }

    for item in items {
        match item {
            Item::Record(r) if r.is_pub && !r.is_pub_pkg => {
                let exposed: Vec<ApiRecordField> = r
                    .fields
                    .iter()
                    .filter(|f| f.is_pub && !f.is_ghost)
                    .map(|f| ApiRecordField {
                        name: f.name.clone(),
                        ty: format_type_canon(&f.ty, &aliases),
                        predicate: f.predicate.as_ref().map(|e| format_expr_canon(e, &aliases)),
                    })
                    .collect();
                let exposed_fields = if exposed.is_empty() {
                    None
                } else {
                    Some(exposed)
                };
                let details = ApiDetails::Record {
                    type_params: format_type_params_decl(
                        &r.type_params,
                        &r.type_param_bounds,
                        &aliases,
                    ),
                    is_linear: r.is_linear,
                    is_ghost: r.is_ghost,
                    repr: extract_repr_attr(&r.attrs, &aliases),
                    is_packed: has_attr_any(
                        &r.attrs,
                        &["ffi.packed", "mem.packed", "packed", "std.ffi.packed"],
                    ),
                    is_thread_local: has_attr_any(
                        &r.attrs,
                        &["mem.thread_local", "thread_local", "std.mem.thread_local"],
                    ),
                    exposed_fields,
                    where_clauses: r
                        .where_clauses
                        .iter()
                        .map(|w| format_expr_canon(w, &aliases))
                        .collect(),
                };
                entries.push(build_entry(pkg, &r.name, details, None));
            }
            Item::Enum(e) if e.is_pub && !e.is_pub_pkg => {
                let variants = e
                    .variants
                    .iter()
                    .map(|v| ApiEnumVariant {
                        name: v.name.clone(),
                        payload_tys: v
                            .fields
                            .iter()
                            .map(|f| format_type_canon(&f.ty, &aliases))
                            .collect(),
                    })
                    .collect();
                let details = ApiDetails::Enum {
                    type_params: format_type_params_decl(
                        &e.type_params,
                        &e.type_param_bounds,
                        &aliases,
                    ),
                    repr: extract_repr_attr(&e.attrs, &aliases),
                    variants,
                };
                entries.push(build_entry(pkg, &e.name, details, None));
            }
            Item::Interface(tr) if tr.is_pub && !tr.is_pub_pkg => {
                let methods = tr
                    .methods
                    .iter()
                    .map(|m| ApiTraitMethod {
                        name: m.name.clone(),
                        type_params: format_type_params_decl(
                            &m.type_params,
                            &m.type_param_bounds,
                            &aliases,
                        ),
                        params: m
                            .params
                            .iter()
                            .map(|p| extract_param(p, &aliases))
                            .collect(),
                        ret_ty: m
                            .ret_ty
                            .as_ref()
                            .map(|t| format_type_canon(t, &aliases))
                            .unwrap_or_else(|| "Unit".to_string()),
                        guarantees: extract_guarantees(&m.attrs, m.is_pure, m.is_async, false),
                        requires: m
                            .requires
                            .iter()
                            .map(|e| format_expr_canon(e, &aliases))
                            .collect(),
                        ensures: m
                            .ensures
                            .iter()
                            .map(|e| format_expr_canon(e, &aliases))
                            .collect(),
                        has_default: m.default_body.is_some(),
                    })
                    .collect();
                let details = ApiDetails::Trait {
                    type_params: format_type_params_decl(
                        &tr.type_params,
                        &tr.type_param_bounds,
                        &aliases,
                    ),
                    supertraits: tr
                        .supertraits
                        .iter()
                        .map(|t| format_type_canon(t, &aliases))
                        .collect(),
                    assoc_types: tr.assoc_types.clone(),
                    methods,
                };
                entries.push(build_entry(pkg, &tr.name, details, None));
            }
            Item::TypeAlias(ta) if ta.is_pub && !ta.is_pub_pkg => {
                let mut derives = ta.distinct_derives();
                derives.sort();
                derives.dedup();
                let details = ApiDetails::TypeAlias {
                    is_distinct: ta.is_distinct,
                    type_params: format_type_params_decl(
                        &ta.type_params,
                        &ta.type_param_bounds,
                        &aliases,
                    ),
                    derives,
                    base_ty: format_type_canon(&ta.base, &aliases),
                    where_pred: ta
                        .predicate
                        .as_ref()
                        .map(|e| format_expr_canon(e, &aliases)),
                };
                entries.push(build_entry(pkg, &ta.name, details, None));
            }
            Item::Const(c) if c.is_pub && !c.is_pub_pkg => {
                let details = ApiDetails::Const {
                    ty: format_type_canon(&c.ty, &aliases),
                };
                entries.push(build_entry(pkg, &c.name, details, None));
            }
            Item::Fn(f) if f.is_pub && !f.is_pub_pkg && !f.is_test => {
                let details = ApiDetails::Callable {
                    receiver: None,
                    type_params: format_type_params_decl(
                        &f.type_params,
                        &f.type_param_bounds,
                        &aliases,
                    ),
                    params: f
                        .params
                        .iter()
                        .map(|p| extract_param(p, &aliases))
                        .collect(),
                    ret_ty: f
                        .ret_ty
                        .as_ref()
                        .map(|t| format_type_canon(t, &aliases))
                        .unwrap_or_else(|| "Unit".to_string()),
                    guarantees: extract_guarantees(&f.attrs, f.is_pure, f.is_async, f.is_unsafe),
                    requires: f
                        .requires
                        .iter()
                        .map(|e| format_expr_canon(e, &aliases))
                        .collect(),
                    ensures: f
                        .ensures
                        .iter()
                        .map(|e| format_expr_canon(e, &aliases))
                        .collect(),
                };
                entries.push(build_entry(pkg, &f.name, details, None));
            }
            Item::Impl(imp) => {
                let target_ty = format_type_canon(&imp.target_ty, &aliases);
                let target_base = base_type_name(&target_ty);
                if private_types.contains(&target_base) {
                    continue;
                }
                if let Some(ref iface) = imp.interface {
                    let trait_name = format_type_canon(iface, &aliases);
                    let details = ApiDetails::Impl {
                        trait_name: trait_name.clone(),
                        target_ty: target_ty.clone(),
                    };
                    entries.push(build_entry(
                        pkg,
                        &format!("{} for {}", trait_name, target_ty),
                        details,
                        None,
                    ));
                } else {
                    for m in &imp.methods {
                        if !m.is_pub || m.is_pub_pkg || m.is_test {
                            continue;
                        }
                        let mut combined_tp = format_type_params_decl(
                            &imp.type_params,
                            &imp.type_param_bounds,
                            &aliases,
                        );
                        for mtp in
                            format_type_params_decl(&m.type_params, &m.type_param_bounds, &aliases)
                        {
                            if !combined_tp.contains(&mtp) {
                                combined_tp.push(mtp);
                            }
                        }
                        let details = ApiDetails::Callable {
                            receiver: Some(target_ty.clone()),
                            type_params: combined_tp,
                            params: m
                                .params
                                .iter()
                                .map(|p| extract_param(p, &aliases))
                                .collect(),
                            ret_ty: m
                                .ret_ty
                                .as_ref()
                                .map(|t| format_type_canon(t, &aliases))
                                .unwrap_or_else(|| "Unit".to_string()),
                            guarantees: extract_guarantees(
                                &m.attrs,
                                m.is_pure,
                                m.is_async,
                                m.is_unsafe,
                            ),
                            requires: m
                                .requires
                                .iter()
                                .map(|e| format_expr_canon(e, &aliases))
                                .collect(),
                            ensures: m
                                .ensures
                                .iter()
                                .map(|e| format_expr_canon(e, &aliases))
                                .collect(),
                        };
                        entries.push(build_entry(pkg, &m.name, details, None));
                    }
                }
            }
            Item::AttrDecl(ad) if ad.is_pub && !ad.is_pub_pkg => {
                let details = ApiDetails::Attr {
                    params: ad
                        .params
                        .iter()
                        .map(|p| extract_param(p, &aliases))
                        .collect(),
                };
                entries.push(build_entry(pkg, &ad.name, details, None));
            }
            Item::Macro(mc) if mc.is_pub && !mc.is_pub_pkg => {
                let details = ApiDetails::Macro {
                    params: mc.params.clone(),
                };
                entries.push(build_entry(pkg, &mc.name, details, None));
            }
            Item::Bitfield(bf) if bf.is_pub && !bf.is_pub_pkg => {
                let details = ApiDetails::Bitfield {
                    backing_ty: format_type_canon(&bf.backing_ty, &aliases),
                    fields: bf.fields.iter().map(|f| (f.name.clone(), f.bits)).collect(),
                };
                entries.push(build_entry(pkg, &bf.name, details, None));
            }
            Item::Union(u) if u.is_pub && !u.is_pub_pkg => {
                let details = ApiDetails::Union {
                    fields: u
                        .fields
                        .iter()
                        .map(|f| ApiRecordField {
                            name: f.name.clone(),
                            ty: format_type_canon(&f.ty, &aliases),
                            predicate: f.predicate.as_ref().map(|e| format_expr_canon(e, &aliases)),
                        })
                        .collect(),
                };
                entries.push(build_entry(pkg, &u.name, details, None));
            }
            _ => {}
        }
    }
    entries
}

/// Walks a `std/` directory root and extracts the deterministic sorted `ApiSpec` for all
/// production stdlib packages (`*_test.taut` files are excluded).
pub fn extract_std_api_spec(
    std_root: &Path,
    pkg_filter: Option<&str>,
) -> Result<ApiSpec, String> {
    if !std_root.is_dir() {
        return Err(format!(
            "standard library directory `{}` does not exist",
            std_root.display()
        ));
    }
    let mut pkg_dirs: Vec<(String, PathBuf)> = Vec::new();
    collect_std_pkg_dirs(std_root, std_root, &mut pkg_dirs)?;
    pkg_dirs.sort_by(|a, b| a.0.cmp(&b.0));

    let mut dedup: BTreeMap<String, ApiEntry> = BTreeMap::new();
    for (pkg_name, dir) in pkg_dirs {
        if let Some(prefix) = pkg_filter {
            if pkg_name != prefix && !pkg_name.starts_with(&format!("{}.", prefix)) {
                continue;
            }
        }
        let mut files: Vec<PathBuf> = Vec::new();
        for ent in fs::read_dir(&dir)
            .map_err(|e| format!("failed to read `{}`: {}", dir.display(), e))?
        {
            let ent = ent.map_err(|e| e.to_string())?;
            let p = ent.path();
            if crate::is_package_source_file(&p) && !crate::is_test_source_file(&p) {
                files.push(p);
            }
        }
        files.sort();
        for f in files {
            let raw = fs::read_to_string(&f)
                .map_err(|e| format!("failed to read `{}`: {}", f.display(), e))?;
            let src = if taut_syntax::literate::is_markdown_path(&f) {
                taut_syntax::literate::extract_literate_taut(&raw)
            } else {
                raw
            };
            let file_entries = extract_file_api_entries(&pkg_name, &src, &f.display().to_string())?;
            for entry in file_entries {
                dedup
                    .entry(entry.canonical_line.clone())
                    .or_insert(entry);
            }
        }
    }

    Ok(ApiSpec {
        entries: dedup.into_values().collect(),
    })
}

fn collect_std_pkg_dirs(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let mut has_prod = false;
    let mut subdirs = Vec::new();
    for ent in fs::read_dir(dir).map_err(|e| format!("failed to read `{}`: {}", dir.display(), e))?
    {
        let ent = ent.map_err(|e| e.to_string())?;
        let p = ent.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !name.starts_with('.') && name != "target" {
                subdirs.push(p);
            }
        } else if crate::is_package_source_file(&p) && !crate::is_test_source_file(&p) {
            has_prod = true;
        }
    }
    if has_prod && dir != root {
        let rel = dir
            .strip_prefix(root)
            .map_err(|e| e.to_string())?
            .to_string_lossy()
            .replace('\\', "/");
        let dotted = format!("std.{}", rel.trim_matches('/').replace('/', "."));
        out.push((dotted, dir.to_path_buf()));
    }
    subdirs.sort();
    for sd in subdirs {
        collect_std_pkg_dirs(root, &sd, out)?;
    }
    Ok(())
}


pub use crate::api_spec_parse::{load_api_dir, parse_api_line, parse_api_text};
