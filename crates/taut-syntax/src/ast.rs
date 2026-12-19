use crate::node_id::{NodeId, NodeProvenance};
use crate::span::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

mod serde_span_pair_map {
    use serde::{Deserialize, Deserializer, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<S: Serializer>(
        map: &BTreeMap<(usize, usize), Vec<u32>>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(map.iter())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BTreeMap<(usize, usize), Vec<u32>>, D::Error> {
        let entries: Vec<((usize, usize), Vec<u32>)> = Vec::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}

/// Per-file module visibility metadata recorded by `project.rs` when loading multi-file programs.
/// Enforces default-qualified dotted imports (`import std.core as types` -> `types.xxx`) unless
/// explicitly brought into unqualified scope via `import mod.*` or `import mod.{a, b}`.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct FileVisibility {
    /// Package ID owning this file (same-package items are always visible unqualified).
    pub own_pkg_id: u32,
    /// Package IDs imported via wildcard `import pkg.*`.
    pub glob_pkgs: Vec<u32>,
    /// Explicitly imported unqualified symbol names (`import pkg.{a, b}` or `import pkg.a`)
    /// mapping canonical symbol name -> allowed defining package IDs (supports complementary overloads).
    pub direct_items: BTreeMap<String, Vec<u32>>,
    /// Spans `(start, end)` inside this file resolved from an explicit qualified namespace access
    /// (e.g. `types.Positive`, `math.min`, `nn.Linear`) -> allowed defining package IDs.
    #[serde(default, with = "serde_span_pair_map")]
    pub qualified_spans: BTreeMap<(usize, usize), Vec<u32>>,
    /// Imported module namespaces in this file (`ns_alias -> (included_pkg_ids, import_path)`)
    /// for actionable `E0108`/`E0106` diagnostics.
    pub imported_namespaces: BTreeMap<String, (Vec<u32>, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComptimeDiagnostic {
    pub code: String,
    pub message: String,
    pub span: Span,
    #[serde(default)]
    pub notes: Vec<String>,
    /// True ONLY for compiler-emitted non-fatal warnings (e.g. `W0455`); user
    /// `@comptime.check` `compile_error_at(...)` diagnostics MUST stay `false`
    /// so custom error codes starting with `'W'` (e.g. `"WIRE001"`) fail closed.
    #[serde(default)]
    pub is_warning: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Program {
    pub items: Vec<Item>,
    #[serde(default)]
    pub source_files: Vec<String>,
    /// Maps `file_id` (index into `source_files`) -> `package_id`.
    /// Files within the same directory package share the same `package_id`.
    #[serde(default)]
    pub file_packages: Vec<u32>,
    /// Maps `file_id` -> package root ID (shared across all subpackages under the same `taut.toml` or `std/` root)
    /// for enforcing `pub(pkg)` visibility.
    #[serde(default)]
    pub file_pkg_roots: Vec<u32>,
    /// File IDs that came from `*_test.taut` files (production files may never depend on them).
    #[serde(default)]
    pub test_file_ids: Vec<u32>,
    /// Per-file strict import visibility table indexed by `file_id` (empty for single-file parses).
    #[serde(default)]
    pub file_visibility: Vec<FileVisibility>,
    /// `[configuration]` key-value map from `taut.toml` for compile-time queries.
    #[serde(default)]
    pub build_config: BTreeMap<String, String>,
    /// Preserved compile-time-only items (`macro`, `comptime fn`) after expansion for IDE/LSP navigation.
    #[serde(default)]
    pub comptime_items: Vec<Item>,
    /// Structured diagnostics emitted by module attribute resolution or `@comptime.check` hooks.
    #[serde(default)]
    pub comptime_diagnostics: Vec<ComptimeDiagnostic>,
    /// Named JSON/text build & verification artifacts emitted by `@comptime.check` hooks
    /// (e.g. `"sync.manifest"`, `"verify.protocol_cases"`).
    #[serde(default)]
    pub comptime_artifacts: BTreeMap<String, String>,
    /// Macro/comptime/derive expansion provenance table mapping expanded `NodeId` -> source origin.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub node_provenance: BTreeMap<NodeId, NodeProvenance>,
    /// Active target environment used when evaluating `@cfg(...)` / `@target(...)` attributes (`DEF-54`).
    #[serde(default)]
    pub target_cfg: crate::TargetCfg,
    /// File IDs whose source contained any `@cfg(...)` or `@target(...)` conditional attribute (`DEF-54`).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub target_filtered_files: BTreeSet<u32>,
    /// Deterministic manifest of sandboxed `@embed(...)` static `.rodata` assets:
    /// sorted `(declaring_file_id, relative_posix_path, content_sha256_hex)`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub embedded_assets: Vec<(u32, String, String)>,
    /// Trusted resolver-produced `@embed` directory handle facts bound to exact declaration
    /// identity `(file_id, span_start, span_end)` (populated exclusively by `taut_pkg::embed`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub embedded_dir_consts: BTreeMap<String, EmbeddedDirConstMeta>,
}

/// Trusted compiler-resolved metadata for an `@embed("dir/")` `EmbedDir` constant.
/// Bound to exact declaration identity `(file_id, span_start, span_end)` so a forged or
/// duplicate same-named `const` declaration can never inherit trusted directory facts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EmbeddedDirConstMeta {
    pub file_id: u32,
    pub span_start: usize,
    pub span_end: usize,
    pub dir_id: i64,
    pub entry_count: i64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportNamed {
    pub name: String,
    #[serde(default)]
    pub alias: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ImportKind {
    /// Legacy string path: `import "std/text/text.taut" [as t]`
    FilePath(String),
    /// Go-style dotted import: `import pkg.subpkg [as alias]` (or item import `import pkg.subpkg.Item`)
    Package(Vec<String>),
    /// Wildcard import: `import pkg.subpkg.*`
    Glob(Vec<String>),
    /// Selective import: `import pkg.subpkg.{Type1, Type2 as T2, fn1}`
    Selective {
        segments: Vec<String>,
        names: Vec<ImportNamed>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MacroDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    pub params: Vec<String>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttrDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    /// Canonical module-qualified (or `@builtin_attr(...)`) attribute ID assigned during loading.
    #[serde(default)]
    pub canonical_name: Option<String>,
    pub params: Vec<ParamDecl>,
    pub span: Span,
}

impl AttrDecl {
    pub fn canonical(&self) -> &str {
        self.canonical_name.as_deref().unwrap_or(&self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Attr {
    pub name: String,
    /// Original user-written spelling before module attribute resolution (e.g. `"web.get"`).
    #[serde(default)]
    pub source_name: Option<String>,
    pub args: Vec<AttrArg>,
    pub span: Span,
}

impl Attr {
    pub fn display_name(&self) -> &str {
        self.source_name.as_deref().unwrap_or(&self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttrArg {
    pub key: Option<String>,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Item {
    Import {
        #[serde(default)]
        is_pub: bool,
        path: String,
        #[serde(default)]
        alias: Option<String>,
        #[serde(default)]
        kind: Option<ImportKind>,
        span: Span,
    },
    Macro(MacroDecl),
    AttrDecl(AttrDecl),
    ComptimeBlock(Block),
    MacroCall {
        name: String,
        args: Vec<Expr>,
        span: Span,
    },
    TypeAlias(TypeAliasDecl),
    Record(RecordDecl),
    Enum(EnumDecl),
    Interface(InterfaceDecl),
    Impl(ImplDecl),
    Fn(FnDecl),
    ExternFn(ExternFnDecl),
    Bitfield(BitfieldDecl),
    Union(UnionDecl),
    Const(ConstDecl),
}

impl Item {
    pub fn set_pub_pkg(&mut self, v: bool) {
        match self {
            Item::Fn(d) => d.is_pub_pkg = v,
            Item::Const(d) => d.is_pub_pkg = v,
            Item::ExternFn(d) => d.is_pub_pkg = v,
            Item::Record(d) => d.is_pub_pkg = v,
            Item::Enum(d) => d.is_pub_pkg = v,
            Item::Bitfield(d) => d.is_pub_pkg = v,
            Item::Union(d) => d.is_pub_pkg = v,
            Item::TypeAlias(d) => d.is_pub_pkg = v,
            Item::Interface(d) => d.is_pub_pkg = v,
            Item::Macro(d) => d.is_pub_pkg = v,
            Item::AttrDecl(d) => d.is_pub_pkg = v,
            _ => {}
        }
    }

    pub fn is_pub_pkg(&self) -> bool {
        match self {
            Item::Fn(d) => d.is_pub_pkg,
            Item::Const(d) => d.is_pub_pkg,
            Item::ExternFn(d) => d.is_pub_pkg,
            Item::Record(d) => d.is_pub_pkg,
            Item::Enum(d) => d.is_pub_pkg,
            Item::Bitfield(d) => d.is_pub_pkg,
            Item::Union(d) => d.is_pub_pkg,
            Item::TypeAlias(d) => d.is_pub_pkg,
            Item::Interface(d) => d.is_pub_pkg,
            Item::Macro(d) => d.is_pub_pkg,
            Item::AttrDecl(d) => d.is_pub_pkg,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InterfaceDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    #[serde(default)]
    pub supertraits: Vec<TypeExpr>,
    pub assoc_types: Vec<String>,
    pub methods: Vec<InterfaceMethodDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InterfaceMethodDecl {
    pub attrs: Vec<Attr>,
    pub is_pure: bool,
    pub is_async: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    pub params: Vec<ParamDecl>,
    pub ret_ty: Option<TypeExpr>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub default_body: Option<Block>,
    pub span: Span,
}

impl InterfaceMethodDecl {
    /// Returns `true` iff this trait item is a formal `@verify.law` specification obligation
    /// (verified on every `impl`, reused as an axiom by generic callers, and erased to 0 bytes at runtime).
    pub fn is_verify_law(&self) -> bool {
        self.attrs.iter().any(|a| a.name == "verify.law")
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImplDecl {
    pub attrs: Vec<Attr>,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    /// `None` for inherent `impl Target { ... }`, `Some(Iface)` for `impl Iface for Target { ... }`.
    pub interface: Option<TypeExpr>,
    pub target_ty: TypeExpr,
    pub assoc_bindings: Vec<(String, TypeExpr)>,
    pub methods: Vec<FnDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeAliasDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    /// `true` for nominal distinct `type Name = Base [where ...]` (default, `D-54`: zero-cost nominal
    /// type with 0 implicit inheritance); `false` for transparent `alias Name = Target [where ...]`.
    #[serde(default)]
    pub is_distinct: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_defaults: BTreeMap<String, TypeExpr>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    #[serde(default)]
    pub variadic_param: Option<String>,
    pub base: TypeExpr,
    pub predicate: Option<Expr>,
    pub span: Span,
}

impl TypeAliasDecl {
    /// Returns all trait names listed in `@derive(...)` attributes on this type alias (`D-54`).
    pub fn distinct_derives(&self) -> Vec<String> {
        let mut out = Vec::new();
        for a in &self.attrs {
            if a.name == "derive" {
                for arg in &a.args {
                    match &arg.value.kind {
                        ExprKind::Ident(name) | ExprKind::Str(name) => out.push(name.clone()),
                        _ => {}
                    }
                }
            }
        }
        out
    }

    /// Returns `true` iff this `@distinct` type explicitly derived `iface` (`D-54`).
    pub fn has_distinct_derive(&self, iface: &str) -> bool {
        if !self.is_distinct {
            return false;
        }
        let derives = self.distinct_derives();
        match iface {
            "Json" | "ToJson" | "FromJson" | "Serialize" | "Deserialize" => derives.iter().any(|d| {
                matches!(
                    d.as_str(),
                    "Json" | "ToJson" | "FromJson" | "Serialize" | "Deserialize"
                )
            }),
            "PartialEq" => derives
                .iter()
                .any(|d| matches!(d.as_str(), "PartialEq" | "Eq" | "PartialOrd" | "Ord")),
            "PartialOrd" => derives
                .iter()
                .any(|d| matches!(d.as_str(), "PartialOrd" | "Ord")),
            other => derives.iter().any(|d| d == other),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RecordDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    #[serde(default)]
    pub is_ghost: bool,
    #[serde(default)]
    pub is_linear: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_defaults: BTreeMap<String, TypeExpr>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    pub fields: Vec<FieldDecl>,
    pub where_clauses: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FieldDecl {
    pub attrs: Vec<Attr>,
    #[serde(default)]
    pub is_pub: bool,
    #[serde(default)]
    pub is_ghost: bool,
    pub name: String,
    pub ty: TypeExpr,
    #[serde(default)]
    pub bit_width: Option<u32>,
    pub predicate: Option<Expr>,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_defaults: BTreeMap<String, TypeExpr>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VariantDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
    /// `true` when declared with struct-like named fields (`Variant { a Int, b Bool }`),
    /// `false` for unit (`Variant`) or positional tuple (`Variant(Int, Bool)`) variants.
    #[serde(default)]
    pub has_named_fields: bool,
    pub predicate: Option<Expr>,
    #[serde(default)]
    pub discriminant: Option<i64>,
    pub span: Span,
}

impl VariantDecl {
    /// Returns `true` when this variant has struct-like named fields (`Variant { ... }`).
    pub fn is_named_fields(&self) -> bool {
        self.has_named_fields
            || (!self.fields.is_empty()
                && !self.fields.iter().all(|f| {
                    f.name.starts_with('_')
                        && f.name.len() > 1
                        && f.name[1..].bytes().all(|b| b.is_ascii_digit())
                }))
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub is_pure: bool,
    pub is_async: bool,
    pub is_test: bool,
    #[serde(default)]
    pub is_unsafe: bool,
    #[serde(default)]
    pub is_comptime: bool,
    #[serde(default)]
    pub is_ghost: bool,
    pub name: String,
    pub type_params: Vec<String>,
    #[serde(default)]
    pub type_param_bounds: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub type_param_where: BTreeMap<String, Expr>,
    pub params: Vec<ParamDecl>,
    pub ret_ty: Option<TypeExpr>,
    #[serde(default)]
    pub effects: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    #[serde(default)]
    pub decreases: Vec<Expr>,
    pub body: Block,
    pub span: Span,
}

impl FnDecl {
    /// Returns effect polymorphism parameter names declared via `[..., effect E]` (ADR-0001 D04).
    pub fn effect_params(&self) -> Vec<String> {
        self.type_param_bounds
            .iter()
            .filter_map(|(k, bs)| {
                if bs.iter().any(|b| b == "__effect__") {
                    Some(k.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Returns true if this function is a `@verify.law` trait/impl law obligation (erased to 0 bytes at runtime).
    pub fn is_verify_law(&self) -> bool {
        self.attrs.iter().any(|a| a.name == "verify.law")
    }

    /// Returns true if this function is a schema-evolution lens (`@evolve.migration` or carries `@vN` versioned parameter/return types).
    pub fn is_evolution_lens_fn(&self) -> bool {
        fn ty_has_version(ty: &TypeExpr) -> bool {
            match ty {
                TypeExpr::Named { version, args, .. } => {
                    version.is_some() || args.iter().any(ty_has_version)
                }
                TypeExpr::Dyn { args, .. } => args.iter().any(ty_has_version),
                TypeExpr::Tuple(ts, _) => ts.iter().any(ty_has_version),
                TypeExpr::Fn { params, ret, .. } => {
                    params.iter().any(ty_has_version)
                        || ret.as_deref().is_some_and(ty_has_version)
                }
                TypeExpr::Array { elem, .. } => ty_has_version(elem),
            }
        }
        self.attrs.iter().any(|a| a.name == "evolve.migration")
            || self.params.iter().any(|p| ty_has_version(&p.ty))
            || self.ret_ty.as_ref().is_some_and(ty_has_version)
    }

    /// Returns declared effect names from trailing `/ E, io[Fs, Net], async` clause on the function signature.
    pub fn declared_effects(&self) -> Vec<String> {
        self.effects.clone()
    }

    /// Returns the explicit capability set when the function declares `/ io[Cap1, Cap2]` or `/ io[]`.
    /// Returns `None` if no fine-grained `io[...]` capability restriction is declared on the signature.
    pub fn declared_io_caps(&self) -> Option<BTreeSet<String>> {
        let mut has_cap_decl = false;
        let mut caps = BTreeSet::new();
        for eff in self.declared_effects() {
            if eff == "io[]" {
                has_cap_decl = true;
            } else if let Some(inner) = eff.strip_prefix("io[").and_then(|s| s.strip_suffix(']')) {
                has_cap_decl = true;
                for part in inner.split(',') {
                    let c = part.trim();
                    if !c.is_empty() {
                        caps.insert(c.to_string());
                    }
                }
            }
        }
        if has_cap_decl {
            Some(caps)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExternFnDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub abi: String,
    pub name: String,
    /// Original C link symbol name preserved when package-isolation mangles `name` (e.g. `__p2__open` -> `"open"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub c_symbol: Option<String>,
    pub params: Vec<ParamDecl>,
    pub ret_ty: Option<TypeExpr>,
    #[serde(default)]
    pub is_variadic: bool,
    pub link_lib: Option<String>,
    pub span: Span,
}

impl ExternFnDecl {
    #[inline]
    pub fn link_symbol(&self) -> &str {
        self.c_symbol.as_deref().unwrap_or(&self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BitfieldFieldDecl {
    pub name: String,
    #[serde(default)]
    pub ty: Option<TypeExpr>,
    pub bits: u32,
    #[serde(default)]
    pub predicate: Option<Expr>,
    #[serde(default)]
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BitfieldDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    pub backing_ty: TypeExpr,
    pub fields: Vec<BitfieldFieldDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UnionDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    pub name: String,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

/// Storage class for top-level `const` vs restricted `@static_global var` / `@thread_local var` (D-35).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum StaticStorage {
    #[default]
    Const,
    StaticGlobal,
    ThreadLocal,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConstDecl {
    pub attrs: Vec<Attr>,
    pub is_pub: bool,
    #[serde(default)]
    pub is_pub_pkg: bool,
    #[serde(default)]
    pub storage: StaticStorage,
    pub name: String,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

impl ConstDecl {
    pub fn is_mutable_static(&self) -> bool {
        !matches!(self.storage, StaticStorage::Const)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParamDecl {
    pub is_inout: bool,
    pub is_comptime: bool,
    #[serde(default)]
    pub is_variadic: bool,
    pub name: String,
    pub ty: TypeExpr,
    pub predicate: Option<Expr>,
    #[serde(default)]
    pub default: Option<Expr>,
    pub span: Span,
}

impl ParamDecl {
    /// Inside a function body/contract and after variadic lowering, `...xs T` has type `List[T]`.
    pub fn effective_type(&self) -> TypeExpr {
        if self.is_variadic {
            TypeExpr::Named {
                name: "List".into(),
                version: None,
                args: vec![self.ty.clone()],
                span: self.span,
            }
        } else {
            self.ty.clone()
        }
    }
}

/// Optional purity, parameter names/`inout` flags, and behavioral contracts on a
/// function type (`pure fn(x Int) Int requires x >= 0 ensures result >= 0` or `fn(inout Tx)`).
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct FnTypeContract {
    #[serde(default)]
    pub is_pure: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_names: Vec<Option<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_inout: Vec<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<Expr>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<Expr>,
}

impl FnTypeContract {
    pub fn is_empty(&self) -> bool {
        !self.is_pure
            && self.param_names.iter().all(Option::is_none)
            && self.param_inout.iter().all(|&b| !b)
            && self.requires.is_empty()
            && self.ensures.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeExpr {
    Named {
        name: String,
        version: Option<String>,
        args: Vec<TypeExpr>,
        span: Span,
    },
    Dyn {
        interface: String,
        args: Vec<TypeExpr>,
        span: Span,
    },
    Tuple(Vec<TypeExpr>, Span),
    Fn {
        params: Vec<TypeExpr>,
        ret: Option<Box<TypeExpr>>,
        #[serde(default)]
        effects: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        contract: Option<Box<FnTypeContract>>,
        span: Span,
    },
    Array {
        elem: Box<TypeExpr>,
        len: usize,
        span: Span,
    },
}

impl TypeExpr {
    pub fn span(&self) -> Span {
        match self {
            TypeExpr::Named { span, .. }
            | TypeExpr::Dyn { span, .. }
            | TypeExpr::Tuple(_, span)
            | TypeExpr::Fn { span, .. }
            | TypeExpr::Array { span, .. } => *span,
        }
    }

    /// Constructs a keyword-named type argument (e.g. `DType = Float16` in `Matrix[4, 8, DType = Float16]`).
    pub fn named_arg(key: String, value: TypeExpr, span: Span) -> Self {
        TypeExpr::Named {
            name: format!("__named__:{}", key),
            version: None,
            args: vec![value],
            span,
        }
    }

    /// Extracts `(key, value)` if this `TypeExpr` is a keyword-named type argument (`DType = Float16`).
    pub fn as_named_arg(&self) -> Option<(&str, &TypeExpr)> {
        if let TypeExpr::Named { name, args, .. } = self {
            if let Some(key) = name.strip_prefix("__named__:") {
                if args.len() == 1 {
                    return Some((key, &args[0]));
                }
            }
        }
        None
    }

    pub fn display_name(&self) -> String {
        if let Some((k, v)) = self.as_named_arg() {
            return format!("{} = {}", k, v.display_name());
        }
        match self {
            TypeExpr::Named {
                name,
                version,
                args,
                ..
            } => {
                let mut out = name.clone();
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
                        out.push_str(&a.display_name());
                    }
                    out.push(']');
                }
                out
            }
            TypeExpr::Dyn {
                interface, args, ..
            } => {
                let mut out = format!("dyn {}", interface);
                if !args.is_empty() {
                    out.push('[');
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&a.display_name());
                    }
                    out.push(']');
                }
                out
            }
            TypeExpr::Tuple(elems, _) => {
                let parts: Vec<_> = elems.iter().map(|e| e.display_name()).collect();
                format!("({})", parts.join(", "))
            }
            TypeExpr::Fn { params, ret, effects, contract, .. } => {
                let c = contract.as_deref();
                let parts: Vec<String> = params
                    .iter()
                    .enumerate()
                    .map(|(i, e)| {
                        let io = c.and_then(|c| c.param_inout.get(i).copied()).unwrap_or(false);
                        let nm = c.and_then(|c| c.param_names.get(i).and_then(|n| n.as_deref()));
                        match (io, nm) {
                            (true, Some(n)) => format!("inout {} {}", n, e.display_name()),
                            (true, None) => format!("inout {}", e.display_name()),
                            (false, Some(n)) => format!("{} {}", n, e.display_name()),
                            (false, None) => e.display_name(),
                        }
                    })
                    .collect();
                let prefix = if c.is_some_and(|c| c.is_pure) { "pure fn" } else { "fn" };
                let mut out = match ret {
                    Some(r) => format!("{}({}) {}", prefix, parts.join(", "), r.display_name()),
                    None => format!("{}({})", prefix, parts.join(", ")),
                };
                if !effects.is_empty() {
                    out.push_str(" / ");
                    out.push_str(&effects.join(", "));
                }
                out
            }
            TypeExpr::Array { elem, len, .. } => {
                format!("Array[{}, {}]", elem.display_name(), len)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProofTacticStep {
    pub tactic: String,
    pub args: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ForBinding {
    Ident(String),
    Tuple(Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LambdaParam {
    #[serde(default)]
    pub is_inout: bool,
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
        is_mut: bool,
        span: Span,
    },
    LetTuple {
        names: Vec<String>,
        ty: Option<TypeExpr>,
        value: Expr,
        is_mut: bool,
        span: Span,
    },
    /// First-class record destructuring (`let Rec { a, b = alias, .. } = expr`).
    /// Preserves all field bindings (including `_`) and `has_rest` so `D-63` visibility (`E0235`)
    /// and `@linear` exact-once field unpacking (`E0821`) are verified without synthetic temp names.
    LetRecord {
        ty: TypeExpr,
        /// `(field_name, bind_name, field_span)` — retains `bind_name == "_"` for linear & visibility checks.
        fields: Vec<(String, String, Span)>,
        #[serde(default)]
        has_rest: bool,
        value: Expr,
        is_mut: bool,
        span: Span,
    },
    Assign {
        #[serde(default)]
        id: NodeId,
        target: Expr,
        op: AssignOp,
        value: Expr,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Assert {
        cond: Expr,
        /// Optional scoped proof block (`assert P by { ... }`) verified in isolation
        /// and 0-byte erased from runtime codegen.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof: Option<Block>,
        span: Span,
    },
    Phase {
        target: String,
        body: Block,
        span: Span,
    },
    While {
        #[serde(default)]
        label: Option<String>,
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Box<Expr>>,
        body: Block,
        span: Span,
    },
    For {
        #[serde(default)]
        label: Option<String>,
        binding: ForBinding,
        iter: Expr,
        step: Option<Box<Expr>>,
        #[serde(default)]
        invariants: Vec<Expr>,
        #[serde(default)]
        decreases: Option<Box<Expr>>,
        body: Block,
        span: Span,
    },
    Break {
        #[serde(default)]
        label: Option<String>,
        #[serde(default)]
        value: Option<Box<Expr>>,
        span: Span,
    },
    Continue {
        #[serde(default)]
        label: Option<String>,
        span: Span,
    },
    Defer {
        body: Block,
        span: Span,
    },
    Ghost {
        body: Block,
        /// When `Some`, this is a Layer-3 `proof { ... }` LCF tactic block (gated behind `import std.proof`
        /// and 100% 0-byte erased at runtime).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof_steps: Option<Vec<ProofTacticStep>>,
        span: Span,
    },
    Expr {
        expr: Expr,
        #[serde(default)]
        is_discard: bool,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AssignOp {
    Set,
    AddSet,
    SubSet,
    MulSet,
    DivSet,
    BitAndSet,
    BitOrSet,
    BitXorSet,
    ShlSet,
    ShrSet,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    #[serde(default)]
    pub id: NodeId,
}

impl Expr {
    #[inline]
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self {
            kind,
            span,
            id: NodeId::DUMMY,
        }
    }

    #[inline]
    pub fn with_id(kind: ExprKind, span: Span, id: NodeId) -> Self {
        Self { kind, span, id }
    }
}

/// Explicit cast mode for the chained cast quartet (`D-08`/`D-76`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum CastMode {
    /// Chained `x.as(T)`: MUST be statically proved lossless/in-range (or inside `wrapping { ... }`);
    /// unproved narrowing/sign-changing/lossy numeric casts fail at compile time with `E0413`.
    #[default]
    Proved,
    /// Chained `x.as!(T)`: explicit runtime-checked cast (elides trap when proved safe;
    /// rejected under `@verify.checkfree` with `E0622` unless proved trap-free).
    CheckedTrap,
    /// Chained `x.wrapping_as(T)`: two's-complement bit-truncation / sign-reinterpretation
    /// (100% equivalent to `wrapping { x.as(T) }`, 0 traps, allowed in `@verify.checkfree`).
    Wrapping,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    /// Zero-alloc static `.rodata` byte pointer (`c"..."` with trailing `\0`, type `Ptr[UInt8]`, D-55).
    CStr(Vec<u8>),
    /// Zero-alloc static `.rodata` byte view (`b"..."`, type `Span[UInt8]` with static `.len`, D-55).
    ByteStr(Vec<u8>),
    Ident(String),
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<CallArg>,
    },
    GenericInst {
        expr: Box<Expr>,
        type_args: Vec<TypeExpr>,
    },
    Field {
        target: Box<Expr>,
        field: String,
    },
    TupleIndex {
        target: Box<Expr>,
        index: usize,
    },
    Index {
        target: Box<Expr>,
        index: Box<Expr>,
    },
    Try(Box<Expr>),
    Range {
        start: Box<Expr>,
        end: Box<Expr>,
    },
    Lambda {
        params: Vec<LambdaParam>,
        ret_ty: Option<TypeExpr>,
        body: Box<Expr>,
    },
    RecordLit {
        name: String,
        version: Option<String>,
        fields: Vec<(String, Expr)>,
    },
    RecordUpdate {
        name: String,
        version: Option<String>,
        base: Box<Expr>,
        fields: Vec<(String, Expr)>,
    },
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    ArrayRepeat {
        value: Box<Expr>,
        len: usize,
    },
    Cast {
        expr: Box<Expr>,
        ty: TypeExpr,
        #[serde(default)]
        mode: CastMode,
    },
    /// Chained fallible cast `x.as?(T)` returning `Option[T]` (0 heap alloc, `D-76`).
    TryCast {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Unsafe(Block),
    /// Block-scoped two's-complement wrapping integer arithmetic (`wrapping { ... }`).
    Wrapping(Block),
    Comptime(Block),
    ComptimeIf {
        cond: Box<Expr>,
        then_block: Block,
        else_branch: Option<Box<Expr>>,
    },
    ComptimeFor {
        binding: String,
        iter: Box<Expr>,
        body: Block,
    },
    MacroCall {
        name: String,
        args: Vec<Expr>,
    },
    /// Hygienic quoted expression fragment: `quote expr { ... }` (ADR-0004).
    QuoteExpr(Block),
    /// Hygienic quoted declaration/item fragment: `quote items { ... }` (ADR-0004).
    QuoteItems(Vec<Item>),
    /// Hygienic quoted `match` arm fragment: `quote match_arms { ... }` (D-27).
    QuoteMatchArms(Vec<MatchArm>),
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_branch: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    /// Chained pure `Bool` pattern predicate `x.match(Pat1 | Pat2)` (`D-76`).
    /// Forbids fresh variable bindings (`E0306`) and desugars 1:1 to `match x { Pat => true, _ => false }`.
    MatchPred {
        scrutinee: Box<Expr>,
        patterns: Vec<Pattern>,
    },
    Block(Block),
    Await(Box<Expr>),
    Old(Box<Expr>),
    Quantifier {
        is_forall: bool,
        var: String,
        /// When `Some`, this is an unbounded typed quantifier (`forall x T { ... }`).
        /// When `None`, `lo..hi` gives a bounded integer range (`forall i in lo..hi: ...`).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        var_ty: Option<Box<TypeExpr>>,
        /// Optional SMT E-matching trigger expressions (`@verify.trigger(f(x))`).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        triggers: Vec<Expr>,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    UnitValue {
        value: i64,
        unit: String,
    },
}

/// Canonical SI / domain unit scaling for `ExprKind::UnitValue` (e.g. `64 KiB` -> `65536`, `2 s` -> `2000`).
pub fn unit_value_scaled(value: i64, unit: &str) -> i64 {
    match unit {
        "KiB" => value.saturating_mul(1024),
        "MiB" => value.saturating_mul(1024 * 1024),
        "GiB" => value.saturating_mul(1024 * 1024 * 1024),
        "s" => value.saturating_mul(1000),
        "m" => value.saturating_mul(60_000),
        _ => value,
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallArg {
    pub name: Option<String>,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MatchArm {
    pub patterns: Vec<Pattern>,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    Wildcard(Span),
    Int(i64, Span),
    Bool(bool, Span),
    Str(String, Span),
    Ident(String, Span),
    Variant {
        name: String,
        binding: Option<String>,
        span: Span,
    },
    VariantMulti {
        name: String,
        patterns: Vec<Pattern>,
        span: Span,
    },
    Tuple(Vec<Pattern>, Span),
    Record {
        name: String,
        fields: Vec<(String, Pattern)>,
        has_rest: bool,
        span: Span,
    },
    Range {
        start: i64,
        end: i64,
        inclusive: bool,
        span: Span,
    },
    /// Range pattern with one or both endpoints referencing named `const` values
    /// (e.g. `OP_ADD..=OP_XOR`, `0..=MAX_OP`, `types.OP_ADD..=types.OP_XOR`);
    /// desugared to `Pattern::Range` during `expand_comptime_and_macros` (`D-03`).
    ConstRange {
        start_const: Option<String>,
        start_int: Option<i64>,
        end_const: Option<String>,
        end_int: Option<i64>,
        inclusive: bool,
        span: Span,
    },
    Bind {
        name: String,
        pat: Box<Pattern>,
        span: Span,
    },
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Wildcard(s)
            | Pattern::Int(_, s)
            | Pattern::Bool(_, s)
            | Pattern::Str(_, s)
            | Pattern::Ident(_, s)
            | Pattern::Tuple(_, s)
            | Pattern::Variant { span: s, .. }
            | Pattern::VariantMulti { span: s, .. }
            | Pattern::Record { span: s, .. }
            | Pattern::Range { span: s, .. }
            | Pattern::ConstRange { span: s, .. }
            | Pattern::Bind { span: s, .. } => *s,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Or,
    And,
    Implies,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    MatMul,
    Concat,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Or => "||",
            BinOp::And => "&&",
            BinOp::Implies => "=>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::MatMul => "@",
            BinOp::Concat => "++",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::BitAnd => "&",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ResolvedCallArg {
    pub arg: CallArg,
    pub is_default: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CallArgError {
    PositionalAfterNamed {
        span: Span,
    },
    UnknownNamed {
        name: String,
        span: Span,
    },
    DuplicateArg {
        name: String,
        span: Span,
    },
    TooManyPositional {
        expected_min: usize,
        expected_max: usize,
        found: usize,
        span: Span,
    },
    MissingRequired {
        missing: Vec<String>,
        expected_min: usize,
        expected_max: usize,
        found: usize,
        span: Span,
    },
}

/// Canonicalizes positional, keyword-named (`seed = 71`), default (`seed Int = 42`),
/// and variadic (`...rest T`, packed into `ExprKind::List(...)`) call arguments into
/// parameter declaration order.
pub fn resolve_call_args(
    params: &[ParamDecl],
    args: &[CallArg],
    call_span: Span,
) -> Result<Vec<ResolvedCallArg>, Vec<CallArgError>> {
    let has_variadic = params.last().is_some_and(|p| p.is_variadic);
    let fixed_count = if has_variadic {
        params.len() - 1
    } else {
        params.len()
    };
    let mut slots: Vec<Option<ResolvedCallArg>> = vec![None; params.len()];
    let mut var_items: Vec<Expr> = Vec::new();
    let mut errors: Vec<CallArgError> = Vec::new();
    let mut seen_named = false;
    let mut next_pos = 0usize;

    for a in args {
        if let Some(ref k) = a.name {
            seen_named = true;
            if let Some(idx) = params[..fixed_count].iter().position(|p| p.name == *k) {
                if slots[idx].is_some() {
                    errors.push(CallArgError::DuplicateArg {
                        name: k.clone(),
                        span: a.value.span,
                    });
                } else {
                    slots[idx] = Some(ResolvedCallArg {
                        arg: CallArg {
                            name: None,
                            value: a.value.clone(),
                        },
                        is_default: false,
                    });
                }
            } else {
                errors.push(CallArgError::UnknownNamed {
                    name: k.clone(),
                    span: a.value.span,
                });
            }
        } else if seen_named {
            errors.push(CallArgError::PositionalAfterNamed { span: a.value.span });
        } else if next_pos < fixed_count {
            slots[next_pos] = Some(ResolvedCallArg {
                arg: CallArg {
                    name: None,
                    value: a.value.clone(),
                },
                is_default: false,
            });
            next_pos += 1;
        } else if has_variadic {
            var_items.push(a.value.clone());
        } else {
            next_pos += 1;
        }
    }

    let expected_min = params[..fixed_count]
        .iter()
        .filter(|p| p.default.is_none())
        .count();
    if !has_variadic && next_pos > params.len() {
        errors.push(CallArgError::TooManyPositional {
            expected_min,
            expected_max: params.len(),
            found: args.len(),
            span: call_span,
        });
    }

    if has_variadic {
        let pack_span = var_items
            .first()
            .zip(var_items.last())
            .map(|(a, b)| a.span.merge(b.span))
            .unwrap_or(call_span);
        slots[fixed_count] = Some(ResolvedCallArg {
            arg: CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::List(var_items),
                    span: pack_span,
                 id: Default::default() },
            },
            is_default: false,
        });
    }

    let mut missing = Vec::new();
    for (idx, p) in params[..fixed_count].iter().enumerate() {
        if slots[idx].is_none() {
            if let Some(ref def) = p.default {
                slots[idx] = Some(ResolvedCallArg {
                    arg: CallArg {
                        name: None,
                        value: def.clone(),
                    },
                    is_default: true,
                });
            } else {
                missing.push(p.name.clone());
            }
        }
    }

    if !missing.is_empty() {
        errors.push(CallArgError::MissingRequired {
            missing,
            expected_min,
            expected_max: if has_variadic { usize::MAX } else { params.len() },
            found: args.len(),
            span: call_span,
        });
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    Ok(slots.into_iter().map(|s| s.unwrap()).collect())
}

/// Best-effort canonicalization for type inference / error recovery: places positional and
/// matching named arguments into parameter order, packs variadic args, and fills available defaults.
pub fn resolve_call_args_best_effort(
    params: &[ParamDecl],
    args: &[CallArg],
) -> Vec<Option<ResolvedCallArg>> {
    let has_variadic = params.last().is_some_and(|p| p.is_variadic);
    let fixed_count = if has_variadic {
        params.len() - 1
    } else {
        params.len()
    };
    let mut slots: Vec<Option<ResolvedCallArg>> = vec![None; params.len()];
    let mut var_items: Vec<Expr> = Vec::new();
    let mut next_pos = 0usize;
    let mut seen_named = false;
    for a in args {
        if let Some(ref k) = a.name {
            seen_named = true;
            if let Some(idx) = params[..fixed_count].iter().position(|p| p.name == *k) {
                if slots[idx].is_none() {
                    slots[idx] = Some(ResolvedCallArg {
                        arg: CallArg {
                            name: None,
                            value: a.value.clone(),
                        },
                        is_default: false,
                    });
                }
            }
        } else if !seen_named && next_pos < fixed_count {
            slots[next_pos] = Some(ResolvedCallArg {
                arg: CallArg {
                    name: None,
                    value: a.value.clone(),
                },
                is_default: false,
            });
            next_pos += 1;
        } else if !seen_named && has_variadic {
            var_items.push(a.value.clone());
        }
    }
    if has_variadic {
        let pack_span = var_items
            .first()
            .zip(var_items.last())
            .map(|(a, b)| a.span.merge(b.span))
            .unwrap_or_default();
        slots[fixed_count] = Some(ResolvedCallArg {
            arg: CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::List(var_items),
                    span: pack_span,
                 id: Default::default() },
            },
            is_default: false,
        });
    }
    for (idx, p) in params[..fixed_count].iter().enumerate() {
        if slots[idx].is_none() {
            if let Some(ref def) = p.default {
                slots[idx] = Some(ResolvedCallArg {
                    arg: CallArg {
                        name: None,
                        value: def.clone(),
                    },
                    is_default: true,
                });
            }
        }
    }
    slots
}

fn sanitize_overload_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "Any".into()
    } else {
        out
    }
}

fn canonical_scalar_overload_key(name: &str) -> Option<&'static str> {
    match name {
        "Int" | "Int64" | "ISize" => Some("Int"),
        "Float" | "Float64" => Some("Float"),
        "Int8" | "CChar" => Some("Int8"),
        "Int16" => Some("Int16"),
        "Int32" | "CInt" => Some("Int32"),
        "UInt8" | "Byte" => Some("UInt8"),
        "UInt16" => Some("UInt16"),
        "UInt32" | "CUInt" => Some("UInt32"),
        "UInt64" | "USize" | "CSize" => Some("UInt64"),
        "Float16" => Some("Float16"),
        "BFloat16" => Some("BFloat16"),
        "Float32" => Some("Float32"),
        _ => None,
    }
}

fn erased_type_key_rec(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    type_params: &[String],
    depth: usize,
) -> String {
    if depth > 8 {
        return "Any".into();
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                if let Some(idx) = type_params.iter().position(|tp| tp == name) {
                    return format!("T{}", idx);
                }
            }
            if let Some(alias) = type_aliases.get(name) {
                let instantiated = instantiate_alias_base(alias, args);
                return erased_type_key_rec(&instantiated, type_aliases, type_params, depth + 1);
            }
            let head = canonical_scalar_overload_key(name)
                .map(|s| s.to_string())
                .unwrap_or_else(|| sanitize_overload_ident(name));
            // Normalize `Tensor2D[Float32]` / `NdTensor[Float32]` default DType to match bare `Tensor2D` / `NdTensor`
            if (head == "Tensor2D" || head == "NdTensor") && args.len() == 1 {
                let a0 = erased_type_key_rec(&args[0], type_aliases, type_params, depth + 1);
                if a0 == "Float32" {
                    return head;
                }
                return format!("{}_{}", head, a0);
            }
            if args.is_empty() {
                head
            } else {
                let arg_keys: Vec<String> = args
                    .iter()
                    .map(|a| erased_type_key_rec(a, type_aliases, type_params, depth + 1))
                    .collect();
                format!("{}_{}", head, arg_keys.join("_"))
            }
        }
        TypeExpr::Dyn { interface, args, .. } => {
            let head = format!("dyn_{}", sanitize_overload_ident(interface));
            if args.is_empty() {
                head
            } else {
                let arg_keys: Vec<String> = args
                    .iter()
                    .map(|a| erased_type_key_rec(a, type_aliases, type_params, depth + 1))
                    .collect();
                format!("{}_{}", head, arg_keys.join("_"))
            }
        }
        TypeExpr::Tuple(es, _) => {
            let elem_keys: Vec<String> = es
                .iter()
                .map(|e| erased_type_key_rec(e, type_aliases, type_params, depth + 1))
                .collect();
            format!("Tuple{}_{}", es.len(), elem_keys.join("_"))
        }
        TypeExpr::Fn { params, ret, .. } => {
            let pkeys: Vec<String> = params
                .iter()
                .map(|p| erased_type_key_rec(p, type_aliases, type_params, depth + 1))
                .collect();
            let rkey = ret
                .as_ref()
                .map(|r| erased_type_key_rec(r, type_aliases, type_params, depth + 1))
                .unwrap_or_else(|| "Unit".into());
            if pkeys.is_empty() {
                format!("Fn0__{}", rkey)
            } else {
                format!("Fn{}_{}__{}", params.len(), pkeys.join("_"), rkey)
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            let ekey = erased_type_key_rec(elem, type_aliases, type_params, depth + 1);
            format!("Arr{}_{}", len, ekey)
        }
    }
}

/// Computes the canonical erased base-type key for overload resolution and deterministic mangling
/// (strips refinement predicates, expands type aliases, normalizes scalar synonyms like `Int64` -> `Int`).
pub fn erased_type_key(ty: &TypeExpr, type_aliases: &BTreeMap<String, TypeAliasDecl>) -> String {
    erased_type_key_rec(ty, type_aliases, &[], 0)
}

/// Computes the canonical erased parameter signature key for an overloaded function or method.
pub fn overload_sig_key(
    params: &[ParamDecl],
    type_params: &[String],
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> String {
    if params.is_empty() {
        return "unit".into();
    }
    params
        .iter()
        .map(|p| {
            if p.name == "self" {
                "self".to_string()
            } else if p.is_variadic {
                format!("Var__{}", erased_type_key_rec(&p.ty, type_aliases, type_params, 0))
            } else {
                erased_type_key_rec(&p.ty, type_aliases, type_params, 0)
            }
        })
        .collect::<Vec<_>>()
        .join("__")
}

/// Deterministic lowered symbol name for an overloaded function/method (`abs__ov__Int`, `abs__ov__Float`).
pub fn mangled_overload_name(base_name: &str, sig_key: &str) -> String {
    format!("{}__ov__{}", base_name, sig_key)
}

/// Human-readable parameter type list for overload diagnostics (e.g. `(Int, Int)` or `(Int, ...Int)`).
pub fn format_overload_param_sig(params: &[ParamDecl]) -> String {
    let parts: Vec<String> = params
        .iter()
        .filter(|p| p.name != "self")
        .map(|p| {
            if p.is_variadic {
                format!("...{}: {}", p.name, p.ty.display_name())
            } else if p.default.is_some() {
                format!("{}: {} = ...", p.name, p.ty.display_name())
            } else {
                format!("{}: {}", p.name, p.ty.display_name())
            }
        })
        .collect();
    format!("({})", parts.join(", "))
}

/// Resolves positional, keyword-named (`DType = Float16`), default (`DType = Float32`),
/// and variadic const-pack (`...Shape Int`) type arguments into `(param_bindings, variadic_pack)`.
pub fn resolve_type_args(
    type_params: &[String],
    defaults: &BTreeMap<String, TypeExpr>,
    variadic_param: Option<&str>,
    raw_args: &[TypeExpr],
) -> (BTreeMap<String, TypeExpr>, Vec<TypeExpr>) {
    let mut bindings: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut positional: Vec<TypeExpr> = Vec::new();
    for arg in raw_args {
        if let Some((k, v)) = arg.as_named_arg() {
            bindings.insert(k.to_string(), v.clone());
        } else {
            positional.push(arg.clone());
        }
    }
    let mut variadic_pack: Vec<TypeExpr> = Vec::new();
    if let Some(vp) = variadic_param {
        let vp_idx = type_params.iter().position(|p| p == vp).unwrap_or(0);
        let mut pos_iter = positional.into_iter();
        // Bind fixed parameters appearing before `...vp`
        for p in type_params.iter().take(vp_idx) {
            if !bindings.contains_key(p) {
                if let Some(a) = pos_iter.next() {
                    bindings.insert(p.clone(), a);
                }
            }
        }
        // Remaining positional arguments form the variadic pack (e.g. `Tensor[1, 1, 2, 3, 4]`)
        variadic_pack.extend(pos_iter);
    } else {
        let mut pos_iter = positional.into_iter();
        for p in type_params {
            if !bindings.contains_key(p) {
                if let Some(a) = pos_iter.next() {
                    bindings.insert(p.clone(), a);
                }
            }
        }
    }
    // Fill any omitted parameters from defaults (`DType = Float32`)
    for p in type_params {
        if variadic_param != Some(p.as_str()) && !bindings.contains_key(p) {
            if let Some(def) = defaults.get(p) {
                bindings.insert(p.clone(), def.clone());
            }
        }
    }
    (bindings, variadic_pack)
}

/// Recursively substitutes type parameters inside a `TypeExpr` (e.g. `Tensor2D[DType]` -> `Tensor2D[Float16]`).
pub fn instantiate_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if subst.is_empty() {
        return ty.clone();
    }
    if let Some((k, v)) = ty.as_named_arg() {
        let span = match ty {
            TypeExpr::Named { span, .. } => *span,
            _ => Span::default(),
        };
        return TypeExpr::named_arg(k.to_string(), instantiate_type_expr(v, subst), span);
    }
    match ty {
        TypeExpr::Named { name, version, args, span } => {
            if args.is_empty() && version.is_none() {
                if let Some(rep) = subst.get(name) {
                    return rep.clone();
                }
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| instantiate_type_expr(a, subst)).collect(),
                span: *span,
            }
        }
        TypeExpr::Dyn { interface, args, span } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(|a| instantiate_type_expr(a, subst)).collect(),
            span: *span,
        },
        TypeExpr::Tuple(es, span) => {
            TypeExpr::Tuple(es.iter().map(|e| instantiate_type_expr(e, subst)).collect(), *span)
        }
        TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
            params: params.iter().map(|p| instantiate_type_expr(p, subst)).collect(),
            ret: ret.as_ref().map(|r| Box::new(instantiate_type_expr(r, subst))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(instantiate_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
    }
}

pub use crate::ast_alias_subst::{instantiate_alias_base, instantiate_alias_predicate};

impl Expr {
    /// Returns the identifier name if this expression is an `ExprKind::Ident`.
    pub fn as_ident(&self) -> Option<&str> {
        match &self.kind {
            ExprKind::Ident(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Returns the constant integer literal value if this expression is an integer literal
    /// (including negated literals and constant integer casts).
    pub fn const_int_lit(&self) -> Option<i64> {
        match &self.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Unary { op: UnOp::Neg, expr } => expr.const_int_lit().map(|n| n.wrapping_neg()),
            ExprKind::Cast { expr, .. } => expr.const_int_lit(),
            _ => None,
        }
    }

    /// If this expression is a static `.rodata` `c"..."` literal (optionally cast or wrapped in `Distinct.from(...)`), returns its raw bytes.
    pub fn as_static_cstr_bytes(&self) -> Option<&[u8]> {
        match &self.kind {
            ExprKind::CStr(bytes) => Some(bytes.as_slice()),
            ExprKind::Cast { expr, .. } => expr.as_static_cstr_bytes(),
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "from" || field == "new") =>
            {
                args[0].value.as_static_cstr_bytes()
            }
            _ => None,
        }
    }

    /// Evaluates a verified constant initializer for `@static_global`/`@thread_local`
    /// storage into its 64-bit raw bit representation.
    pub fn eval_static_init_bits(&self) -> i64 {
        match &self.kind {
            ExprKind::Int(n) => *n,
            ExprKind::Bool(b) => if *b { 1 } else { 0 },
            ExprKind::Float(f) => f.to_bits() as i64,
            ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
                ExprKind::Int(n) => n.wrapping_neg(),
                ExprKind::Float(f) => (-*f).to_bits() as i64,
                _ => 0,
            },
            ExprKind::Cast { expr, .. } => expr.eval_static_init_bits(),
            ExprKind::Wrapping(b) | ExprKind::Block(b) if b.stmts.is_empty() => b
                .tail
                .as_deref()
                .map_or(0, |t| t.eval_static_init_bits()),
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "from" || field == "new") =>
            {
                args[0].value.eval_static_init_bits()
            }
            _ => 0,
        }
    }
}
