use crate::ast::*;
use crate::node_id::{NodeId, NodeProvenance};
use crate::parser::{parse_expr_str, parse_match_arms_str, parse_type_str, parse_with_file_id};
use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicUsize, Ordering};

static HYGIENE_COUNTER: AtomicUsize = AtomicUsize::new(1);

pub(super) const MAX_STEPS: usize = 1_000_000;
pub(super) const MAX_CALL_DEPTH: usize = 128;
pub(super) const MAX_MACRO_DEPTH: usize = 32;

#[derive(Debug, Clone)]
pub enum CtVal {
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    Bytes(Box<Vec<u8>>),
    BytesSlice(Box<(Vec<u8>, usize, usize)>),
    Unit,
    List(Vec<CtVal>),
    Tuple(Vec<CtVal>),
    Record {
        name: String,
        fields: BTreeMap<String, CtVal>,
    },
    Enum {
        name: String,
        variant: String,
        payload: Vec<CtVal>,
    },
    Type(TypeExpr),
    QuoteExpr(Block),
    QuoteItems(Vec<Item>),
    QuoteMatchArms(Vec<MatchArm>),
}

pub(super) enum Flow {
    Return(CtVal),
    Break(Box<(Option<String>, Option<CtVal>)>),
    Continue(Option<String>),
    Err(String),
}

impl From<String> for Flow {
    fn from(s: String) -> Self {
        Flow::Err(s)
    }
}

pub struct ComptimeContext {
    pub fns: BTreeMap<String, Arc<FnDecl>>,
    pub macros: BTreeMap<String, MacroDecl>,
    pub records: BTreeMap<String, Arc<RecordDecl>>,
    pub enums: BTreeMap<String, Arc<EnumDecl>>,
    pub bitfields: BTreeMap<String, BitfieldDecl>,
    pub unions: BTreeMap<String, UnionDecl>,
    pub aliases: BTreeMap<String, TypeAliasDecl>,
    pub consts: BTreeMap<String, Expr>,
    /// `(target_type_name, interface_name)` pairs from `impl` & `@derive`
    pub impls: BTreeSet<(String, String)>,
    /// User-defined `@derive_impl(TraitName)` compile-time generators (ADR-0005).
    pub derive_impls: BTreeMap<String, Arc<FnDecl>>,
    /// User-defined `@comptime.check` static verifier hooks executed after macro/derive expansion.
    pub comptime_checks: Vec<Arc<FnDecl>>,
    /// Declared attributes (`pub attr ...`) indexed by canonical and short name.
    pub attr_decls: BTreeMap<String, AttrDecl>,
    pub build_config: BTreeMap<String, String>,
    pub all_fns_ordered: Vec<Arc<FnDecl>>,
    pub all_records_ordered: Vec<Arc<RecordDecl>>,
    pub all_enums_ordered: Vec<Arc<EnumDecl>>,
    pub all_impls_ordered: Vec<(String, Arc<ImplDecl>)>,
    pub layout: crate::layout::LayoutEngine,
    /// Temporary provenance sink for macro / comptime / derive expansions collected during Pass 2.
    pub(super) expansion_prov: Mutex<(u32, BTreeMap<NodeId, NodeProvenance>)>,
}

impl ComptimeContext {
    pub fn from_program(prog: &Program) -> Self {
        let layout = crate::layout::LayoutEngine::from_program(prog);
        let mut ctx = Self {
            fns: BTreeMap::new(),
            macros: BTreeMap::new(),
            records: BTreeMap::new(),
            enums: BTreeMap::new(),
            bitfields: BTreeMap::new(),
            unions: BTreeMap::new(),
            aliases: BTreeMap::new(),
            consts: BTreeMap::new(),
            impls: BTreeSet::new(),
            derive_impls: BTreeMap::new(),
            comptime_checks: Vec::new(),
            attr_decls: BTreeMap::new(),
            build_config: prog.build_config.clone(),
            all_fns_ordered: Vec::new(),
            all_records_ordered: Vec::new(),
            all_enums_ordered: Vec::new(),
            all_impls_ordered: Vec::new(),
            layout,
            expansion_prov: Mutex::new((1_000_000, BTreeMap::new())),
        };
        // Seed primitive conformances & prelude refinement aliases directly from
        // canonical Pure-Taut `std/prelude/prelude.taut` + `std/core/ops.taut` (D-80).
        if !crate::prelude::program_has_no_prelude(prog) {
            for item in crate::prelude::prelude_items() {
                if let Item::TypeAlias(ta) = item {
                    ctx.aliases.insert(ta.name.clone(), ta.clone());
                }
            }
            let pw = if prog.target_cfg.pointer_width == 32 { 32 } else { 64 };
            for imp in crate::prelude::prelude_primitive_impl_decls_for_ptr_width(pw) {
                if let Some(iface) = &imp.interface {
                    ctx.impls.insert((imp.target_ty.display_name(), iface.display_name()));
                }
            }
        }
        ctx.index_items(&prog.items);
        ctx
    }

    pub(super) fn index_items(&mut self, items: &[Item]) {
        for item in items {
            match item {
                Item::Fn(f) => {
                    let f_arc = Arc::new(f.clone());
                    for attr in &f.attrs {
                        if attr.name == "derive_impl" {
                            for arg in &attr.args {
                                if let ExprKind::Ident(dname) = &arg.value.kind {
                                    self.derive_impls.insert(dname.clone(), Arc::clone(&f_arc));
                                }
                            }
                        } else if attr.name == "comptime.check" {
                            self.comptime_checks.push(Arc::clone(&f_arc));
                        }
                    }
                    self.fns.insert(f.name.clone(), Arc::clone(&f_arc));
                    self.all_fns_ordered.push(f_arc);
                }
                Item::AttrDecl(a) => {
                    self.attr_decls.insert(a.canonical().to_string(), a.clone());
                    if let Some((_, short)) = a.canonical().rsplit_once('.') {
                        self.attr_decls.entry(short.to_string()).or_insert_with(|| a.clone());
                    }
                }
                Item::Macro(m) => {
                    self.macros.insert(m.name.clone(), m.clone());
                }
                Item::Record(r) => {
                    for attr in &r.attrs {
                        if attr.name == "derive" {
                            for arg in &attr.args {
                                if let ExprKind::Ident(dname) = &arg.value.kind {
                                    self.impls.insert((r.name.clone(), dname.clone()));
                                }
                            }
                        }
                    }
                    let r_arc = Arc::new(r.clone());
                    self.records.insert(r.name.clone(), Arc::clone(&r_arc));
                    self.all_records_ordered.push(r_arc);
                }
                Item::Enum(e) => {
                    let e_arc = Arc::new(e.clone());
                    self.enums.insert(e.name.clone(), Arc::clone(&e_arc));
                    self.all_enums_ordered.push(e_arc);
                }
                Item::Bitfield(b) => {
                    self.bitfields.insert(b.name.clone(), b.clone());
                }
                Item::Union(u) => {
                    self.unions.insert(u.name.clone(), u.clone());
                }
                Item::TypeAlias(t) => {
                    self.aliases.insert(t.name.clone(), t.clone());
                }
                Item::Const(c) => {
                    if !c.is_mutable_static() {
                        let is_self_reexport = matches!(&c.value.kind, ExprKind::Ident(rhs) if rhs == &c.name);
                        if !(is_self_reexport && self.consts.contains_key(&c.name)) {
                            self.consts.insert(c.name.clone(), c.value.clone());
                        }
                    }
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    if let Some(iface) = &imp.interface {
                        let iname = iface.display_name();
                        self.impls.insert((tname.clone(), iname.clone()));
                        if let Some(base) = tname.split('[').next() {
                            self.impls.insert((base.to_string(), iname));
                        }
                    }
                    self.all_impls_ordered.push((tname, Arc::new(imp.clone())));
                }
                _ => {}
            }
        }
    }

    pub fn lookup_enum(&self, name: &str) -> Option<&EnumDecl> {
        if let Some(e) = self.enums.get(name) {
            return Some(e.as_ref());
        }
        let leaf = name.rsplit('.').next().unwrap_or(name);
        if let Some(e) = self.enums.get(leaf) {
            return Some(e.as_ref());
        }
        let suffix = format!("__{}", leaf);
        self.enums
            .iter()
            .find(|(k, _)| k.ends_with(&suffix))
            .map(|(_, e)| e.as_ref())
    }

    pub fn lookup_record(&self, name: &str) -> Option<&RecordDecl> {
        if let Some(r) = self.records.get(name) {
            return Some(r.as_ref());
        }
        let leaf = name.rsplit('.').next().unwrap_or(name);
        if let Some(r) = self.records.get(leaf) {
            return Some(r.as_ref());
        }
        let suffix = format!("__{}", leaf);
        self.records
            .iter()
            .find(|(k, _)| k.ends_with(&suffix))
            .map(|(_, r)| r.as_ref())
    }

    pub fn enum_variant_discriminant(&self, ed: &EnumDecl, variant_name: &str) -> Option<i64> {
        let mut next_disc: i64 = 0;
        for v in &ed.variants {
            let d = v.discriminant.unwrap_or(next_disc);
            if v.name == variant_name {
                return Some(d);
            }
            next_disc = d.wrapping_add(1);
        }
        None
    }

    pub fn lookup_method(
        &self,
        type_name: &str,
        method_name: &str,
        expects_self: bool,
    ) -> Option<&FnDecl> {
        let leaf = type_name
            .split('[')
            .next()
            .unwrap_or(type_name)
            .rsplit('.')
            .next()
            .unwrap_or(type_name);
        let suffix = format!("__{}", leaf);
        for (tname, imp) in &self.all_impls_ordered {
            let tbase = tname.split('[').next().unwrap_or(tname);
            let tleaf = tbase.rsplit('.').next().unwrap_or(tbase);
            let matched_ty = tbase == type_name
                || tleaf == leaf
                || tbase.ends_with(&suffix)
                || type_name.ends_with(&format!("__{}", tleaf));
            if !matched_ty {
                continue;
            }
            for m in &imp.methods {
                if m.name != method_name {
                    continue;
                }
                let has_self = m.params.first().is_some_and(|p| p.name == "self");
                if has_self == expects_self {
                    return Some(m);
                }
            }
        }
        None
    }

    pub fn type_implements(&self, ty: &TypeExpr, iface: &str) -> bool {
        let full = ty.display_name();
        if self.impls.contains(&(full.clone(), iface.to_string())) {
            return true;
        }
        if let TypeExpr::Named { name, .. } = ty {
            if self.impls.contains(&(name.clone(), iface.to_string())) {
                return true;
            }
            if let Some(ta) = self.aliases.get(name) {
                if ta.is_distinct {
                    return ta.has_distinct_derive(iface);
                }
                return self.type_implements(&ta.base, iface);
            }
        }
        false
    }

    pub fn type_kind_str(&self, ty: &TypeExpr) -> String {
        match ty {
            TypeExpr::Tuple(_, _) => "Tuple".into(),
            TypeExpr::Fn { .. } => "Fn".into(),
            TypeExpr::Dyn { .. } => "Dyn".into(),
            TypeExpr::Array { .. } => "Array".into(),
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "CChar" | "CInt" => {
                    "Int".into()
                }
                "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte" | "CUInt" | "CSize" => {
                    "UInt".into()
                }
                "Float" | "Float32" | "Float64" => "Float".into(),
                "Bool" => "Bool".into(),
                "Text" => "Text".into(),
                "List" => "List".into(),
                "Option" => "Option".into(),
                "Result" => "Result".into(),
                "Ptr" | "MutPtr" | "CStr" => "Ptr".into(),
                other => {
                    if self.records.contains_key(other) {
                        "Record".into()
                    } else if self.enums.contains_key(other) {
                        "Enum".into()
                    } else if self.bitfields.contains_key(other) {
                        "Bitfield".into()
                    } else if self.unions.contains_key(other) {
                        "Union".into()
                    } else if let Some(ta) = self.aliases.get(other) {
                        if ta.predicate.is_some() {
                            "Refined".into()
                        } else {
                            self.type_kind_str(&ta.base)
                        }
                    } else {
                        "Unknown".into()
                    }
                }
            },
        }
    }

    fn lookup_alias(&self, name: &str) -> Option<&TypeAliasDecl> {
        let short = name.rsplit('.').next().unwrap_or(name);
        self.aliases.get(name).or_else(|| self.aliases.get(short))
    }

    fn lookup_alias_predicate(&self, ty: &TypeExpr) -> Option<&Expr> {
        let TypeExpr::Named { name, .. } = ty else {
            return None;
        };
        self.lookup_alias(name).and_then(|a| a.predicate.as_ref())
    }

    pub(super) fn resolve_base_ty_name(&self, ty: &TypeExpr) -> String {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if let Some(a) = self.lookup_alias(name) {
                    cur = if !args.is_empty() && !a.type_params.is_empty() {
                        crate::instantiate_alias_base(a, args)
                    } else if args.is_empty() {
                        a.base.clone()
                    } else {
                        break;
                    };
                    continue;
                }
            }
            break;
        }
        cur.display_name()
    }

    pub(super) fn format_attr_arg(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Str(s) => s.clone(),
            ExprKind::Ident(s) => s.clone(),
            ExprKind::Int(n) => n.to_string(),
        ExprKind::UnitValue { value, unit } => format!("{} {}", value, unit),
            ExprKind::Bool(b) => if *b { "true".into() } else { "false".into() },
            _ => format_expr_src(e),
        }
    }

    pub(super) fn span_info_val(span: Span) -> CtVal {
        let mut m = BTreeMap::new();
        m.insert("file_id".into(), CtVal::Int(span.file_id as i64));
        m.insert("line".into(), CtVal::Int(span.line as i64));
        m.insert("col".into(), CtVal::Int(span.col as i64));
        m.insert("start".into(), CtVal::Int(span.start as i64));
        m.insert("end".into(), CtVal::Int(span.end as i64));
        CtVal::Record {
            name: "SpanInfo".into(),
            fields: m,
        }
    }

    pub(super) fn attr_entries_val(attrs: &[Attr]) -> CtVal {
        let entries = attrs
            .iter()
            .map(|a| {
                let mut m = BTreeMap::new();
                m.insert("name".into(), CtVal::Text(a.name.clone()));
                m.insert(
                    "display_name".into(),
                    CtVal::Text(a.display_name().to_string()),
                );
                let arg0 = a
                    .args
                    .first()
                    .map(|ca| Self::format_attr_arg(&ca.value))
                    .unwrap_or_default();
                let all_args: Vec<CtVal> = a
                    .args
                    .iter()
                    .map(|ca| CtVal::Text(Self::format_attr_arg(&ca.value)))
                    .collect();
                let pos_args: Vec<CtVal> = a
                    .args
                    .iter()
                    .filter(|ca| ca.key.is_none())
                    .map(|ca| CtVal::Text(Self::format_attr_arg(&ca.value)))
                    .collect();
                let mut named_keys = Vec::new();
                let mut named_vals = Vec::new();
                for ca in &a.args {
                    if let Some(k) = &ca.key {
                        named_keys.push(CtVal::Text(k.clone()));
                        named_vals.push(CtVal::Text(Self::format_attr_arg(&ca.value)));
                    }
                }
                m.insert("arg".into(), CtVal::Text(arg0));
                m.insert("args".into(), CtVal::List(all_args));
                m.insert("positional_args".into(), CtVal::List(pos_args));
                m.insert("named_keys".into(), CtVal::List(named_keys));
                m.insert("named_vals".into(), CtVal::List(named_vals));
                m.insert("span".into(), Self::span_info_val(a.span));
                CtVal::Record {
                    name: "AttrInfo".into(),
                    fields: m,
                }
            })
            .collect();
        CtVal::List(entries)
    }

    pub(super) fn type_alias_info_val(&self, tname: &str) -> CtVal {
        let mut m = BTreeMap::new();
        let (lookup_name, parsed_args) = match crate::parser::parse_type_str(tname, 0) {
            Ok(TypeExpr::Named { name, args, .. }) if !args.is_empty() => (name, args),
            _ => (tname.to_string(), Vec::new()),
        };
        if let Some(ta) = self
            .lookup_alias(tname)
            .or_else(|| self.lookup_alias(&lookup_name))
            && !ta.is_distinct
        {
            let inst_base = if !parsed_args.is_empty() && !ta.type_params.is_empty() {
                crate::instantiate_alias_base(ta, &parsed_args)
            } else {
                ta.base.clone()
            };
            let base_ty = self.resolve_base_ty_name(&inst_base);
            let ref_src = ta.predicate.as_ref().map(format_expr_src).unwrap_or_default();
            let (mn, mx) = ta
                .predicate
                .as_ref()
                .map(extract_const_int_bounds)
                .unwrap_or((None, None));
            m.insert("exists".into(), CtVal::Bool(true));
            m.insert("name".into(), CtVal::Text(tname.to_string()));
            m.insert("base_ty".into(), CtVal::Text(base_ty));
            m.insert("refinement".into(), CtVal::Text(ref_src));
            m.insert("has_min".into(), CtVal::Bool(mn.is_some()));
            m.insert("min_val".into(), CtVal::Int(mn.unwrap_or(0)));
            m.insert("has_max".into(), CtVal::Bool(mx.is_some()));
            m.insert("max_val".into(), CtVal::Int(mx.unwrap_or(0)));
        } else {
            m.insert("exists".into(), CtVal::Bool(false));
            m.insert("name".into(), CtVal::Text(tname.to_string()));
            m.insert("base_ty".into(), CtVal::Text(tname.to_string()));
            m.insert("refinement".into(), CtVal::Text(String::new()));
            m.insert("has_min".into(), CtVal::Bool(false));
            m.insert("min_val".into(), CtVal::Int(0));
            m.insert("has_max".into(), CtVal::Bool(false));
            m.insert("max_val".into(), CtVal::Int(0));
        }
        CtVal::Record {
            name: "AliasInfo".into(),
            fields: m,
        }
    }

    pub(super) fn fields_of_type(&self, ty: &TypeExpr) -> Vec<CtVal> {
        let TypeExpr::Named { name, .. } = ty else {
            return Vec::new();
        };
        let resolved_name = if let Some(ta) = self.aliases.get(name) {
            ta.base.display_name()
        } else {
            name.clone()
        };
        if let Some(rec) = self.records.get(&resolved_name) {
            let struct_lay = self.layout.struct_layout(&resolved_name);
            return rec
                .fields
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let mut m = BTreeMap::new();
                    let ty_name = f.ty.display_name();
                    let base_ty = self.resolve_base_ty_name(&f.ty);
                    let alias_pred = self.lookup_alias_predicate(&f.ty);
                    let alias_ref_str = alias_pred.map(format_expr_src).unwrap_or_default();
                    let field_ref_str = f.predicate.as_ref().map(format_expr_src).unwrap_or_default();
                    let ref_str = match (&f.predicate, alias_pred) {
                        (Some(fp), Some(ap)) => {
                            format!("({}) && ({})", format_expr_src(ap), format_expr_src(fp))
                        }
                        (Some(fp), None) => format_expr_src(fp),
                        (None, Some(ap)) => format_expr_src(ap),
                        (None, None) => String::new(),
                    };
                    let (byte_offset, byte_size, align) = struct_lay
                        .as_ref()
                        .and_then(|sl| sl.fields.get(idx))
                        .map(|fl| (fl.byte_offset as i64, fl.byte_size as i64, fl.align as i64))
                        .unwrap_or((idx as i64 * 8, 8, 8));
                    m.insert("name".into(), CtVal::Text(f.name.clone()));
                    m.insert("ty".into(), CtVal::Text(ty_name));
                    m.insert("base_ty".into(), CtVal::Text(base_ty));
                    m.insert("index".into(), CtVal::Int(idx as i64));
                    m.insert(
                        "attrs".into(),
                        CtVal::List(
                            f.attrs
                                .iter()
                                .map(|a| CtVal::Text(a.name.clone()))
                                .collect(),
                        ),
                    );
                    m.insert("attr_entries".into(), Self::attr_entries_val(&f.attrs));
                    m.insert(
                        "has_refinement".into(),
                        CtVal::Bool(!ref_str.is_empty()),
                    );
                    m.insert("refinement".into(), CtVal::Text(ref_str));
                    m.insert("alias_refinement".into(), CtVal::Text(alias_ref_str));
                    m.insert("field_refinement".into(), CtVal::Text(field_ref_str));
                    m.insert("byte_offset".into(), CtVal::Int(byte_offset));
                    m.insert("byte_size".into(), CtVal::Int(byte_size));
                    m.insert("align".into(), CtVal::Int(align));
                    m.insert("has_default".into(), CtVal::Bool(f.default.is_some()));
                    m.insert(
                        "default_src".into(),
                        CtVal::Text(
                            f.default
                                .as_ref()
                                .map(format_expr_src)
                                .unwrap_or_default(),
                        ),
                    );
                    CtVal::Record {
                        name: "FieldInfo".into(),
                        fields: m,
                    }
                })
                .collect();
        }
        Vec::new()
    }

    pub(super) fn type_info_val(&self, ty: &TypeExpr) -> CtVal {
        let mut m = BTreeMap::new();
        let tname = ty.display_name();
        m.insert("name".into(), CtVal::Text(tname.clone()));
        m.insert("kind".into(), CtVal::Text(self.type_kind_str(ty)));
        let fields = self.fields_of_type(ty);
        m.insert("field_count".into(), CtVal::Int(fields.len() as i64));
        m.insert("fields".into(), CtVal::List(fields));
        let (type_attrs_slice, where_clauses, type_params, decl_span): (&[Attr], Vec<CtVal>, Vec<CtVal>, Span) =
            if let Some(rec) = self.records.get(&tname) {
                (
                    &rec.attrs,
                    rec.where_clauses
                        .iter()
                        .map(|w| CtVal::Text(format_expr_src(w)))
                        .collect(),
                    rec.type_params.iter().map(|t| CtVal::Text(t.clone())).collect(),
                    rec.span,
                )
            } else if let Some(en) = self.enums.get(&tname) {
                (
                    &en.attrs,
                    Vec::new(),
                    en.type_params.iter().map(|t| CtVal::Text(t.clone())).collect(),
                    en.span,
                )
            } else if let Some(ta) = self.aliases.get(&tname) {
                (
                    &ta.attrs,
                    ta.predicate
                        .iter()
                        .map(|w| CtVal::Text(format_expr_src(w)))
                        .collect(),
                    ta.type_params.iter().map(|t| CtVal::Text(t.clone())).collect(),
                    ta.span,
                )
            } else {
                (&[], Vec::new(), Vec::new(), Span::default())
            };
        let is_distinct_type = self.aliases.get(&tname).is_some_and(|ta| ta.is_distinct);
        m.insert("is_distinct".into(), CtVal::Bool(is_distinct_type));
        m.insert("span".into(), Self::span_info_val(decl_span));
        let type_attrs: Vec<CtVal> = type_attrs_slice
            .iter()
            .map(|a| CtVal::Text(a.name.clone()))
            .collect();
        m.insert("attrs".into(), CtVal::List(type_attrs));
        m.insert("attr_entries".into(), Self::attr_entries_val(type_attrs_slice));
        m.insert("where_clauses".into(), CtVal::List(where_clauses));
        m.insert("type_params".into(), CtVal::List(type_params));
        let (variants, variant_infos, is_unit_enum, repr_ty): (Vec<CtVal>, Vec<CtVal>, bool, String) =
            if let Some(en) = self.enums.get(&tname) {
                let unit_only = en.variants.iter().all(|v| v.fields.is_empty());
                let repr_str = crate::layout::explicit_int_repr_attr(&en.attrs)
                    .map(|t| t.display_name())
                    .unwrap_or_default();
                let vs = en
                    .variants
                    .iter()
                    .map(|v| CtVal::Text(v.name.clone()))
                    .collect();
                let mut next_disc: i64 = 0;
                let vis = en
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(vidx, v)| {
                        let disc = v.discriminant.unwrap_or(next_disc);
                        next_disc = disc.wrapping_add(1);
                        let mut vm = BTreeMap::new();
                        vm.insert("name".into(), CtVal::Text(v.name.clone()));
                        vm.insert("index".into(), CtVal::Int(vidx as i64));
                        vm.insert("discriminant".into(), CtVal::Int(disc));
                        vm.insert(
                            "has_explicit_discriminant".into(),
                            CtVal::Bool(v.discriminant.is_some()),
                        );
                        vm.insert("payload_count".into(), CtVal::Int(v.fields.len() as i64));
                        vm.insert(
                            "payload_types".into(),
                            CtVal::List(
                                v.fields
                                    .iter()
                                    .map(|f| CtVal::Text(f.ty.display_name()))
                                    .collect(),
                            ),
                        );
                        vm.insert(
                            "field_names".into(),
                            CtVal::List(
                                v.fields
                                    .iter()
                                    .map(|f| CtVal::Text(f.name.clone()))
                                    .collect(),
                            ),
                        );
                        vm.insert("has_named_fields".into(), CtVal::Bool(v.is_named_fields()));
                        vm.insert(
                            "predicate".into(),
                            CtVal::Text(
                                v.predicate
                                    .as_ref()
                                    .map(format_expr_src)
                                    .unwrap_or_default(),
                            ),
                        );
                        CtVal::Record {
                            name: "VariantInfo".into(),
                            fields: vm,
                        }
                    })
                    .collect();
                (vs, vis, unit_only, repr_str)
            } else {
                (Vec::new(), Vec::new(), false, String::new())
            };
        m.insert("variants".into(), CtVal::List(variants));
        m.insert("variant_infos".into(), CtVal::List(variant_infos));
        m.insert("is_unit_enum".into(), CtVal::Bool(is_unit_enum));
        m.insert("repr_ty".into(), CtVal::Text(repr_ty));
        let (sz, al) = self.layout.size_and_align(ty);
        let sl = self.layout.struct_layout(&tname);
        m.insert("size".into(), CtVal::Int(sz as i64));
        m.insert("align".into(), CtVal::Int(al as i64));
        m.insert("size_bytes".into(), CtVal::Int(sz as i64));
        m.insert("align_bytes".into(), CtVal::Int(al as i64));
        m.insert("is_repr_c".into(), CtVal::Bool(sl.as_ref().is_some_and(|s| s.is_c_repr)));
        m.insert("is_packed".into(), CtVal::Bool(sl.as_ref().is_some_and(|s| s.is_packed)));
        CtVal::Record {
            name: "TypeInfo".into(),
            fields: m,
        }
    }

    pub(super) fn fn_info_val_ext(
        &self,
        f: &FnDecl,
        owner_type: Option<&str>,
        matched_attr: Option<&Attr>,
    ) -> CtVal {
        let attr_name = matched_attr.map(|a| a.name.clone()).unwrap_or_default();
        let arg0 = matched_attr
            .and_then(|a| a.args.first())
            .map(|ca| Self::format_attr_arg(&ca.value))
            .unwrap_or_default();
        let matched_args: Vec<CtVal> = matched_attr
            .map(|a| {
                a.args
                    .iter()
                    .map(|ca| CtVal::Text(Self::format_attr_arg(&ca.value)))
                    .collect()
            })
            .unwrap_or_default();
        let pnames: Vec<CtVal> = f
            .params
            .iter()
            .map(|p| CtVal::Text(p.name.clone()))
            .collect();
        let ptypes: Vec<CtVal> = f
            .params
            .iter()
            .map(|p| CtVal::Text(p.ty.display_name()))
            .collect();
        let param_infos: Vec<CtVal> = f
            .params
            .iter()
            .enumerate()
            .map(|(idx, p)| {
                let mut pm = BTreeMap::new();
                let ty_name = p.ty.display_name();
                let base_ty = self.resolve_base_ty_name(&p.ty);
                let alias_pred = self.lookup_alias_predicate(&p.ty);
                let alias_ref_str = alias_pred.map(format_expr_src).unwrap_or_default();
                let param_ref_str = p.predicate.as_ref().map(format_expr_src).unwrap_or_default();
                let ref_str = match (&p.predicate, alias_pred) {
                    (Some(pp), Some(ap)) => {
                        format!("({}) && ({})", format_expr_src(ap), format_expr_src(pp))
                    }
                    (Some(pp), None) => format_expr_src(pp),
                    (None, Some(ap)) => format_expr_src(ap),
                    (None, None) => String::new(),
                };
                pm.insert("name".into(), CtVal::Text(p.name.clone()));
                pm.insert("ty".into(), CtVal::Text(ty_name.clone()));
                pm.insert("type_name".into(), CtVal::Text(ty_name));
                pm.insert("base_ty".into(), CtVal::Text(base_ty));
                pm.insert("index".into(), CtVal::Int(idx as i64));
                pm.insert("is_inout".into(), CtVal::Bool(p.is_inout));
                pm.insert("has_refinement".into(), CtVal::Bool(!ref_str.is_empty()));
                pm.insert("refinement".into(), CtVal::Text(ref_str));
                pm.insert("alias_refinement".into(), CtVal::Text(alias_ref_str));
                pm.insert("param_refinement".into(), CtVal::Text(param_ref_str));
                pm.insert("has_default".into(), CtVal::Bool(p.default.is_some()));
                pm.insert(
                    "default_src".into(),
                    CtVal::Text(
                        p.default
                            .as_ref()
                            .map(format_expr_src)
                            .unwrap_or_default(),
                    ),
                );
                CtVal::Record {
                    name: "ParamInfo".into(),
                    fields: pm,
                }
            })
            .collect();
        let ret_ty = f
            .ret_ty
            .as_ref()
            .map(|t| t.display_name())
            .unwrap_or_else(|| "Unit".into());
        let ret_base_ty = f
            .ret_ty
            .as_ref()
            .map(|t| self.resolve_base_ty_name(t))
            .unwrap_or_else(|| "Unit".into());
        let reqs: Vec<CtVal> = f
            .requires
            .iter()
            .map(|e| CtVal::Text(format_expr_src(e)))
            .collect();
        let enss: Vec<CtVal> = f
            .ensures
            .iter()
            .map(|e| CtVal::Text(format_expr_src(e)))
            .collect();
        let full_name = if let Some(owner) = owner_type {
            format!("{}.{}", owner, f.name)
        } else {
            f.name.clone()
        };
        let callees: Vec<CtVal> = collect_direct_callees(&f.body)
            .into_iter()
            .map(CtVal::Text)
            .collect();
        let mut m = BTreeMap::new();
        m.insert("name".into(), CtVal::Text(f.name.clone()));
        m.insert("full_name".into(), CtVal::Text(full_name));
        m.insert(
            "owner_type".into(),
            CtVal::Text(owner_type.unwrap_or("").to_string()),
        );
        m.insert("attr".into(), CtVal::Text(attr_name));
        m.insert("arg".into(), CtVal::Text(arg0));
        m.insert("args".into(), CtVal::List(matched_args));
        m.insert(
            "attrs".into(),
            CtVal::List(f.attrs.iter().map(|a| CtVal::Text(a.name.clone())).collect()),
        );
        m.insert("attr_entries".into(), Self::attr_entries_val(&f.attrs));
        m.insert("param_count".into(), CtVal::Int(f.params.len() as i64));
        m.insert("param_names".into(), CtVal::List(pnames));
        m.insert("param_types".into(), CtVal::List(ptypes));
        m.insert("params".into(), CtVal::List(param_infos));
        m.insert("ret_ty".into(), CtVal::Text(ret_ty.clone()));
        m.insert("return_type".into(), CtVal::Text(ret_ty));
        m.insert("return_base_ty".into(), CtVal::Text(ret_base_ty));
        m.insert("is_pub".into(), CtVal::Bool(f.is_pub));
        m.insert("is_pure".into(), CtVal::Bool(f.is_pure));
        m.insert("is_async".into(), CtVal::Bool(f.is_async));
        m.insert("is_unsafe".into(), CtVal::Bool(f.is_unsafe));
        m.insert("is_ghost".into(), CtVal::Bool(f.is_ghost));
        m.insert("requires".into(), CtVal::List(reqs));
        m.insert("ensures".into(), CtVal::List(enss));
        m.insert("callees".into(), CtVal::List(callees));
        m.insert("span".into(), Self::span_info_val(f.span));
        CtVal::Record {
            name: "FnInfo".into(),
            fields: m,
        }
    }

    pub(super) fn all_fns_of_program(&self) -> Vec<CtVal> {
        let mut out: Vec<CtVal> = self
            .all_fns_ordered
            .iter()
            .map(|f| self.fn_info_val_ext(f, None, None))
            .collect();
        for (owner, imp) in &self.all_impls_ordered {
            for m in &imp.methods {
                out.push(self.fn_info_val_ext(m, Some(owner), None));
            }
        }
        out
    }

    pub(super) fn enums_with_attr_of_program(&self, target_attr: &str) -> Vec<CtVal> {
        self.all_enums_ordered
            .iter()
            .filter(|e| e.attrs.iter().any(|a| a.name == target_attr))
            .map(|e| {
                self.type_info_val(&TypeExpr::Named {
                    name: e.name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: e.span,
                })
            })
            .collect()
    }

    pub(super) fn types_with_attr_of_program(&self, target_attr: &str) -> Vec<CtVal> {
        let mut out = self.records_with_attr_of_program(target_attr);
        out.extend(self.enums_with_attr_of_program(target_attr));
        out
    }

    pub(super) fn impl_info_val(&self, imp: &ImplDecl) -> CtVal {
        let tname = imp.target_ty.display_name();
        let iname = imp
            .interface
            .as_ref()
            .map(|i| i.display_name())
            .unwrap_or_default();
        let methods: Vec<CtVal> = imp
            .methods
            .iter()
            .map(|m| self.fn_info_val_ext(m, Some(&tname), None))
            .collect();
        let mut m = BTreeMap::new();
        m.insert("target_ty".into(), CtVal::Text(tname));
        m.insert("interface".into(), CtVal::Text(iname));
        m.insert(
            "attrs".into(),
            CtVal::List(imp.attrs.iter().map(|a| CtVal::Text(a.name.clone())).collect()),
        );
        m.insert("attr_entries".into(), Self::attr_entries_val(&imp.attrs));
        m.insert("methods".into(), CtVal::List(methods));
        m.insert("span".into(), Self::span_info_val(imp.span));
        CtVal::Record {
            name: "ImplInfo".into(),
            fields: m,
        }
    }

    pub(super) fn impls_with_attr_of_program(&self, target_attr: &str) -> Vec<CtVal> {
        self.all_impls_ordered
            .iter()
            .filter(|(_, imp)| imp.attrs.iter().any(|a| a.name == target_attr))
            .map(|(_, imp)| self.impl_info_val(imp))
            .collect()
    }

    pub(super) fn all_impls_of_program(&self) -> Vec<CtVal> {
        self.all_impls_ordered
            .iter()
            .map(|(_, imp)| self.impl_info_val(imp))
            .collect()
    }

    pub(super) fn callees_of_val(&self, target: &CtVal) -> Vec<CtVal> {
        match target {
            CtVal::Record { fields, .. } => {
                if let Some(CtVal::List(cs)) = fields.get("callees") {
                    return cs.clone();
                }
                if let Some(CtVal::Text(full)) = fields.get("full_name").or_else(|| fields.get("name")) {
                    return self.callees_by_name(full);
                }
                Vec::new()
            }
            CtVal::Text(name) => self.callees_by_name(name),
            _ => Vec::new(),
        }
    }

    pub(super) fn callees_by_name(&self, name: &str) -> Vec<CtVal> {
        if let Some(f) = self.fns.get(name) {
            return collect_direct_callees(&f.body)
                .into_iter()
                .map(CtVal::Text)
                .collect();
        }
        if let Some((owner, mname)) = name.split_once('.') {
            for (o, imp) in &self.all_impls_ordered {
                if o == owner {
                    for m in &imp.methods {
                        if m.name == mname {
                            return collect_direct_callees(&m.body)
                                .into_iter()
                                .map(CtVal::Text)
                                .collect();
                        }
                    }
                }
            }
        }
        Vec::new()
    }

    pub(super) fn records_with_attr_of_program(&self, target_attr: &str) -> Vec<CtVal> {
        self.all_records_ordered
            .iter()
            .filter(|r| r.attrs.iter().any(|a| a.name == target_attr))
            .map(|r| {
                self.type_info_val(&TypeExpr::Named {
                    name: r.name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: r.span,
                })
            })
            .collect()
    }

    pub(super) fn all_records_of_program(&self) -> Vec<CtVal> {
        self.all_records_ordered
            .iter()
            .map(|r| {
                self.type_info_val(&TypeExpr::Named {
                    name: r.name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: r.span,
                })
            })
            .collect()
    }

    pub(super) fn all_enums_of_program(&self) -> Vec<CtVal> {
        self.all_enums_ordered
            .iter()
            .map(|e| {
                self.type_info_val(&TypeExpr::Named {
                    name: e.name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: e.span,
                })
            })
            .collect()
    }

    fn unwrap_alias_chain_for_subtype(&self, ty: &TypeExpr) -> Option<(TypeExpr, Vec<Expr>)> {
        let mut cur = ty.clone();
        let mut preds = Vec::new();
        for _ in 0..16 {
            let TypeExpr::Named { name, args, .. } = &cur else {
                return Some((cur, preds));
            };
            let Some(alias) = self.aliases.get(name) else {
                return Some((cur, preds));
            };
            if alias.is_distinct {
                return Some((cur, preds));
            }
            if alias.predicate.is_some() {
                let p = crate::instantiate_alias_predicate(alias, args)?;
                preds.push(p);
            }
            cur = crate::instantiate_alias_base(alias, args);
        }
        if matches!(&cur, TypeExpr::Named { name, .. } if self.aliases.get(name).is_some_and(|a| !a.is_distinct)) {
            None
        } else {
            Some((cur, preds))
        }
    }

    /// Compile-time refinement subtype check `is_subtype[S, T]()`:
    /// returns `true` when `S == T`, or `T` is the unconstrained base of `S`,
    /// or both `S` and `T` have statically bounded integer intervals with `[S.min, S.max] ⊆ [T.min, T.max]`.
    pub(super) fn is_refinement_subtype(&self, src: &TypeExpr, dst: &TypeExpr) -> bool {
        let sn = src.display_name();
        let dn = dst.display_name();
        if sn == dn {
            return true;
        }
        let Some((s_base_ty, s_preds)) = self.unwrap_alias_chain_for_subtype(src) else {
            return false;
        };
        let Some((d_base_ty, d_preds)) = self.unwrap_alias_chain_for_subtype(dst) else {
            return false;
        };
        let s_base = s_base_ty.display_name();
        let d_base = d_base_ty.display_name();
        if s_base != d_base {
            // Check exact-width scalar widening (e.g. UInt8 <: UInt16 <: UInt32 <: UInt64)
            if d_preds.is_empty()
                && let (Some(sk), Some(dk)) = (
                    crate::layout::ScalarKind::from_name(&s_base),
                    crate::layout::ScalarKind::from_name(&d_base),
                )
                && let (Some(smin), Some(smax), Some(dmin), Some(dmax)) =
                    (sk.min_i128(), sk.max_i128(), dk.min_i128(), dk.max_i128())
                && smin >= dmin
                && smax <= dmax
            {
                return true;
            }
            return false;
        }
        // Target has no refinement predicate -> widening to base always holds!
        if d_preds.is_empty() {
            return true;
        }
        if s_preds.is_empty() {
            return false;
        }
        let mut dmin = i128::MIN;
        let mut dmax = i128::MAX;
        for dp in &d_preds {
            let Some((lo, hi)) = extract_simple_int_bounds(dp) else {
                return false;
            };
            dmin = dmin.max(lo);
            dmax = dmax.min(hi);
        }
        let mut smin = i128::MIN;
        let mut smax = i128::MAX;
        let mut has_s_bound = false;
        for sp in &s_preds {
            if let Some((lo, hi)) = extract_simple_int_bounds(sp) {
                smin = smin.max(lo);
                smax = smax.min(hi);
                has_s_bound = true;
            }
        }
        has_s_bound && smin >= dmin && smax <= dmax
    }

    pub(super) fn fns_with_attr_of_program(&self, target_attr: &str) -> Vec<CtVal> {
        let mut out = Vec::new();
        for f in &self.all_fns_ordered {
            for attr in &f.attrs {
                if attr.name == target_attr {
                    out.push(self.fn_info_val_ext(f, None, Some(attr)));
                }
            }
        }
        for (owner, imp) in &self.all_impls_ordered {
            for m in &imp.methods {
                for attr in &m.attrs {
                    if attr.name == target_attr {
                        out.push(self.fn_info_val_ext(m, Some(owner), Some(attr)));
                    }
                }
            }
        }
        out
    }
}


/// Purely syntactic conversion of a type-position expression (such as `PyObjectHdr`,
/// `List[Int]`, `pkg.Hdr`, `[UInt8; 16]`, `(Int, Float32)`) into a `TypeExpr`.
/// Returns `None` if the expression is not a syntactic type expression (e.g. lowercase
/// local variable or value expression).
pub fn expr_as_type_expr(target: &Expr) -> Option<TypeExpr> {
    let sp = target.span;
    let mk_named = |name: String, args: Vec<TypeExpr>| TypeExpr::Named {
        name,
        version: None,
        args,
        span: sp,
    };
    match &target.kind {
        ExprKind::Ident(name) => {
            if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                Some(mk_named(name.clone(), Vec::new()))
            } else {
                None
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            let head = flatten_attr_id_expr(inner)?;
            Some(mk_named(head, type_args.clone()))
        }
        ExprKind::Index { target: base, index } => {
            let ExprKind::Ident(h) = &base.kind else {
                return None;
            };
            if !h.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                return None;
            }
            let arg_ty = expr_as_type_expr(index)?;
            Some(mk_named(h.clone(), vec![arg_ty]))
        }
        ExprKind::Field { field, .. } => {
            if field.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                let dotted = flatten_attr_id_expr(target)?;
                Some(mk_named(dotted, Vec::new()))
            } else {
                None
            }
        }
        ExprKind::ArrayRepeat { value, len } => {
            let elem = expr_as_type_expr(value)?;
            Some(TypeExpr::Array {
                elem: Box::new(elem),
                len: *len,
                span: sp,
            })
        }
        ExprKind::Tuple(es) => {
            let mut ts = Vec::with_capacity(es.len());
            for e in es {
                ts.push(expr_as_type_expr(e)?);
            }
            Some(TypeExpr::Tuple(ts, sp))
        }
        _ => None,
    }
}

mod eval;
mod eval_builtins;
mod expand;
mod expand_specialize;
pub(crate) mod hygiene;

pub use expand::{eval_comptime_in_fn, expand_comptime_and_macros, expand_local_comptime_blocks};
pub use hygiene::{has_allow_legacy_type_info, legacy_type_info_warning_msg};
use eval::*;
use expand::*;
use expand_specialize::*;
use hygiene::*;

#[cfg(test)]
mod const_cycle_tests {
    use super::*;

    #[test]
    fn self_recursive_const_reexport_does_not_stack_overflow() {
        // Direct self-recursion (`pub const X = X`) and mutual cycle (`A = B; B = A`) must
        // terminate cleanly with a cycle error instead of overflowing the stack.
        let src_cycle = r#"
pub const X Int = X
pub const A Int = B
pub const B Int = A
pub pure fn f(v Int) Int { v }
"#;
        let mut prog = crate::parse(src_cycle).expect("parse cyclic consts");
        expand_comptime_and_macros(&mut prog).expect("expand cyclic consts cleanly");
        let ctx = ComptimeContext::from_program(&prog);
        let mut ev = Evaluator::new(&ctx);
        let err = ev
            .eval_expr(&Expr::new(ExprKind::Ident("X".into()), Span::new(0, 0, 0, 0)))
            .expect_err("self-recursive const must fail with cycle error");
        assert!(
            err.contains("cyclic constant"),
            "expected cyclic constant error, got: {}",
            err
        );
        let err_mut = ev
            .eval_expr(&Expr::new(ExprKind::Ident("A".into()), Span::new(0, 0, 0, 0)))
            .expect_err("mutually recursive const must fail with cycle error");
        assert!(
            err_mut.contains("cyclic constant"),
            "expected cyclic constant error, got: {}",
            err_mut
        );
    }

    #[test]
    fn same_name_const_reexport_preserves_underlying_value() {
        // Simulates `taut-pkg` merging `mod.X = 42` followed by root's `pub const X = mod.X`
        // rewritten to `pub const X = X`: the real definition `42` must survive and evaluate
        // cleanly without self-recursion.
        let src = r#"
pub const LIMIT Int = 42
pub const LIMIT Int = LIMIT
pub pure fn in_limit(v Int) Bool {
    v.match(0..=LIMIT)
}
"#;
        let mut prog = crate::parse(src).expect("parse re-exported const");
        expand_comptime_and_macros(&mut prog).expect("expand re-exported const");
        let ctx = ComptimeContext::from_program(&prog);
        let mut ev = Evaluator::new(&ctx);
        let val = ev
            .eval_expr(&Expr::new(ExprKind::Ident("LIMIT".into()), Span::new(0, 0, 0, 0)))
            .expect("re-exported const should resolve to underlying value");
        assert!(
            matches!(val, CtVal::Int(42)),
            "expected CtVal::Int(42), got: {:?}",
            val
        );
    }
}
