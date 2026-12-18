//! Standalone Pre-Verification Name, Type, and Lexical Scope Resolution Pass (`resolve.rs`).
//!
//! Runs strictly BEFORE `CheckerCtx` (typechecking, L0 abstract interpretation, and L1 Z3 SMT)
//! inside `check_program_with_strict_overflow`. By resolving all type names, record literals,
//! lexical value bindings, assignment targets, and specification identifiers in a single closed
//! pass with ZERO `"Any"` fallback, this prevents the entire class of Fail-Open bugs where an
//! unresolved symbol silently decays to `"Any"` in the frontend and only fails downstream in
//! LLVM / Cranelift codegen.
//!
//! Pure TCB module (`H16`): zero subprocess invocation, zero network/filesystem I/O.

use crate::checker::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Single source of truth for built-in/prelude type names shared with `CheckerCtx::is_known_type_name`.
pub(crate) fn is_builtin_type_name(name: &str) -> bool {
    ScalarKind::from_name(name).is_some()
        || SimdKind::from_name(name).is_some()
        || matches!(
            name,
            "Bool"
                | "Text"
                | "Bytes"
                | "BytesSlice"
                | "MutSpan"
                | "Option"
                | "Result"
                | "List"
                | "Map"
                | "Set"
                | "Range"
                | "Array"
                | "Ptr"
                | "MutPtr"
                | "CStr"
                | "CVoid"
                | "AtomicInt"
                | "Mutex"
                | "Channel"
                | "Weak"
                | "Future"
                | "Simd"
                | "Cell"
                | "Unit"
                | "Self"
                | "Never"
                | "Any"
                | "GhostSeq"
                | "GhostMap"
                | "GhostSet"
                | "GhostMultiset"
        )
}

/// Output of the standalone pre-verification resolution pass.
#[derive(Debug, Clone, Default)]
pub struct ResolveReport {
    pub diagnostics: Vec<Diagnostic>,
}

/// Runs standalone closed-world name, type, record-literal, and lexical-scope resolution
/// over `program` before typechecking and SMT verification.
pub fn resolve_program(program: &Program) -> ResolveReport {
    resolve_program_skipping_pkgs(program, &BTreeSet::new())
}

/// Same as `resolve_program`, skipping body/declaration checks for items belonging to packages
/// already certified via verified `.tautmeta` cache hits (while still indexing all declarations
/// globally so missed packages resolve cross-package references identically).
pub(crate) fn resolve_program_skipping_pkgs(
    program: &Program,
    skipped_pkg_ids: &BTreeSet<u32>,
) -> ResolveReport {
    let mut r = Resolver::new(program);
    r.resolve_all(program, skipped_pkg_ids);
    ResolveReport {
        diagnostics: r.diagnostics,
    }
}

struct Resolver {
    known_types: BTreeSet<String>,
    record_like: BTreeSet<String>,
    enums: BTreeSet<String>,
    enum_variants: BTreeSet<String>,
    consts: BTreeSet<String>,
    fns: BTreeSet<String>,
    /// Per `file_id`, imported module alias names (e.g. `import std.math as m` -> `"m"`).
    imported_namespaces: BTreeMap<u32, BTreeSet<String>>,
    diagnostics: Vec<Diagnostic>,
}

impl Resolver {
    fn new(program: &Program) -> Self {
        let mut known_types = BTreeSet::new();
        let mut record_like = BTreeSet::new();
        let mut enums = BTreeSet::new();
        let mut enum_variants = BTreeSet::new();
        let mut consts = BTreeSet::new();
        let mut fns = BTreeSet::new();
        let mut imported_namespaces: BTreeMap<u32, BTreeSet<String>> = BTreeMap::new();

        // Standard prelude constructors & canonical `std/prelude/prelude.taut` type/trait names
        for v in ["Some", "None", "Ok", "Err", "Option.Some", "Option.None", "Result.Ok", "Result.Err"] {
            enum_variants.insert(v.to_string());
        }
        if !taut_syntax::prelude::program_has_no_prelude(program) {
            for tname in taut_syntax::prelude::prelude_type_names() {
                known_types.insert(tname.clone());
            }
            record_like.insert("Span".to_string());
        }

        for (fid, vis) in program.file_visibility.iter().enumerate() {
            let entry = imported_namespaces.entry(fid as u32).or_default();
            for ns in vis.imported_namespaces.keys() {
                entry.insert(ns.clone());
            }
        }

        for item in &program.items {
            match item {
                Item::Import { path, alias, span, .. } => {
                    let ns = alias
                        .clone()
                        .unwrap_or_else(|| path.rsplit('.').next().unwrap_or(path).to_string());
                    imported_namespaces
                        .entry(span.file_id)
                        .or_default()
                        .insert(ns);
                }
                Item::Record(rec) => {
                    known_types.insert(rec.name.clone());
                    record_like.insert(rec.name.clone());
                }
                Item::Bitfield(bf) => {
                    known_types.insert(bf.name.clone());
                    record_like.insert(bf.name.clone());
                }
                Item::Union(u) => {
                    known_types.insert(u.name.clone());
                    record_like.insert(u.name.clone());
                }
                Item::Enum(en) => {
                    known_types.insert(en.name.clone());
                    enums.insert(en.name.clone());
                    for v in &en.variants {
                        enum_variants.insert(v.name.clone());
                        let qname = format!("{}.{}", en.name, v.name);
                        enum_variants.insert(qname.clone());
                        if v.is_named_fields() {
                            record_like.insert(v.name.clone());
                            record_like.insert(qname);
                        }
                    }
                }
                Item::TypeAlias(ta) => {
                    known_types.insert(ta.name.clone());
                    // Refined type aliases over records can also appear in record-literal position
                    // if aliased directly, though normally base record name is used.
                }
                Item::Interface(iface) => {
                    known_types.insert(iface.name.clone());
                }
                Item::Const(c) => {
                    consts.insert(c.name.clone());
                }
                Item::Fn(f) => {
                    fns.insert(f.name.clone());
                }
                Item::ExternFn(ef) => {
                    fns.insert(ef.name.clone());
                }
                Item::Impl(_)
                | Item::Macro(_)
                | Item::AttrDecl(_)
                | Item::ComptimeBlock(_)
                | Item::MacroCall { .. } => {}
            }
        }

        Self {
            known_types,
            record_like,
            enums,
            enum_variants,
            consts,
            fns,
            imported_namespaces,
            diagnostics: Vec::new(),
        }
    }

    fn is_known_type(&self, name: &str, type_params: &BTreeSet<String>) -> bool {
        if type_params.contains(name)
            || self.known_types.contains(name)
            || is_builtin_type_name(name)
            || self.consts.contains(name)
            || name.parse::<i64>().is_ok()
        {
            return true;
        }
        // Associated type path (`Self.Item`, `T.Output`, `Iter.Item`)
        if let Some((head, _)) = name.split_once('.') {
            return head == "Self"
                || type_params.contains(head)
                || self.known_types.contains(head)
                || is_builtin_type_name(head);
        }
        false
    }

    fn is_imported_ns(&self, file_id: u32, name: &str) -> bool {
        self.imported_namespaces
            .get(&file_id)
            .is_some_and(|s| s.contains(name))
            || self
                .imported_namespaces
                .get(&0)
                .is_some_and(|s| s.contains(name))
    }

    fn is_value_ident_resolved(
        &self,
        name: &str,
        locals: &BTreeSet<String>,
        type_params: &BTreeSet<String>,
    ) -> bool {
        locals.contains(name)
            || name == "None"
            || name == "_"
            || name == "__opt_chain_wrap"
            || name.starts_with('.')
            || self.consts.contains(name)
            || self.enum_variants.contains(name)
            || self.fns.contains(name)
            || type_params.contains(name)
            || taut_syntax::builtins::lookup_builtin_decl(name).is_some()
    }

    fn check_type_expr(&mut self, ty: &TypeExpr, type_params: &BTreeSet<String>, ctx: &str) {
        match ty {
            TypeExpr::Named {
                name, args, span, ..
            } => {
                if let Some((_, val_ty)) = ty.as_named_arg() {
                    self.check_type_expr(val_ty, type_params, ctx);
                    return;
                }
                if !self.is_known_type(name, type_params) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("unknown type `{}` in `{}`", name, ctx),
                        span: *span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                for a in args {
                    self.check_type_expr(a, type_params, ctx);
                }
            }
            TypeExpr::Dyn { args, .. } => {
                // Interface existence itself is checked by `check_dyn_type_valid` (`E0500`).
                for a in args {
                    self.check_type_expr(a, type_params, ctx);
                }
            }
            TypeExpr::Tuple(elems, _) => {
                for e in elems {
                    self.check_type_expr(e, type_params, ctx);
                }
            }
            TypeExpr::Fn { params, ret, .. } => {
                for p in params {
                    self.check_type_expr(p, type_params, ctx);
                }
                if let Some(r) = ret {
                    self.check_type_expr(r, type_params, ctx);
                }
            }
            TypeExpr::Array { elem, .. } => {
                self.check_type_expr(elem, type_params, ctx);
            }
        }
    }

    fn resolve_all(&mut self, program: &Program, skipped_pkg_ids: &BTreeSet<u32>) {
        let empty_tp = BTreeSet::new();
        for item in &program.items {
            if !skipped_pkg_ids.is_empty() {
                let fid = crate::db::item_file_id(item) as usize;
                let pid = program.file_packages.get(fid).copied().unwrap_or(0);
                if skipped_pkg_ids.contains(&pid) {
                    continue;
                }
            }
            match item {
                Item::Record(rec) => {
                    let tp: BTreeSet<String> = rec.type_params.iter().cloned().collect();
                    for f in &rec.fields {
                        self.check_type_expr(&f.ty, &tp, &rec.name);
                        if let Some(def) = &f.default {
                            let locals = BTreeSet::new();
                            self.check_expr(def, &locals, &tp, rec.span.file_id, &rec.name);
                        }
                    }
                    for def_ty in rec.type_param_defaults.values() {
                        self.check_type_expr(def_ty, &tp, &rec.name);
                    }
                }
                Item::Enum(en) => {
                    let tp: BTreeSet<String> = en.type_params.iter().cloned().collect();
                    for v in &en.variants {
                        let mut v_locals = BTreeSet::new();
                        v_locals.insert("self".into());
                        for pty in &v.fields {
                            self.check_type_expr(&pty.ty, &tp, &en.name);
                            v_locals.insert(pty.name.clone());
                            if let Some(def) = &pty.default {
                                let empty = BTreeSet::new();
                                self.check_expr(def, &empty, &tp, en.span.file_id, &en.name);
                            }
                            if let Some(fpred) = &pty.predicate {
                                self.check_expr(fpred, &v_locals, &tp, en.span.file_id, &en.name);
                            }
                        }
                        if let Some(vpred) = &v.predicate {
                            let ctx = format!("{}.{}", en.name, v.name);
                            self.check_expr(vpred, &v_locals, &tp, en.span.file_id, &ctx);
                        }
                    }
                }
                Item::Bitfield(bf) => {
                    self.check_type_expr(&bf.backing_ty, &empty_tp, &bf.name);
                    for f in &bf.fields {
                        if let Some(fty) = &f.ty {
                            self.check_type_expr(fty, &empty_tp, &bf.name);
                        }
                    }
                }
                Item::Union(u) => {
                    for f in &u.fields {
                        self.check_type_expr(&f.ty, &empty_tp, &u.name);
                    }
                }
                Item::TypeAlias(ta) => {
                    let tp: BTreeSet<String> = ta.type_params.iter().cloned().collect();
                    self.check_type_expr(&ta.base, &tp, &ta.name);
                }
                Item::Interface(iface) => {
                    let mut tp: BTreeSet<String> = iface.type_params.iter().cloned().collect();
                    tp.insert("Self".into());
                    for assoc in &iface.assoc_types {
                        tp.insert(assoc.clone());
                    }
                    for m in &iface.methods {
                        let mut mtp = tp.clone();
                        for t in &m.type_params {
                            mtp.insert(t.clone());
                        }
                        for p in &m.params {
                            self.check_type_expr(&p.ty, &mtp, &format!("{}.{}", iface.name, m.name));
                        }
                        if let Some(rt) = &m.ret_ty {
                            self.check_type_expr(rt, &mtp, &format!("{}.{}", iface.name, m.name));
                        }
                    }
                }
                Item::ExternFn(ef) => {
                    for p in &ef.params {
                        self.check_type_expr(&p.ty, &empty_tp, &ef.name);
                    }
                    if let Some(rt) = &ef.ret_ty {
                        self.check_type_expr(rt, &empty_tp, &ef.name);
                    }
                }
                Item::Const(c) => {
                    self.check_type_expr(&c.ty, &empty_tp, &c.name);
                    let locals = BTreeSet::new();
                    self.check_expr(&c.value, &locals, &empty_tp, c.span.file_id, &c.name);
                }
                Item::Fn(f) => {
                    self.resolve_fn(f, &empty_tp, None);
                }
                Item::Impl(imp) => {
                    let mut tp: BTreeSet<String> = imp.type_params.iter().cloned().collect();
                    tp.insert("Self".into());
                    for (an, _) in &imp.assoc_bindings {
                        tp.insert(an.clone());
                    }
                    let tname = match &imp.target_ty {
                        TypeExpr::Named { name, .. } => name.clone(),
                        other => other.display_name(),
                    };
                    self.check_type_expr(&imp.target_ty, &tp, &format!("impl {}", tname));
                    for (_, aty) in &imp.assoc_bindings {
                        self.check_type_expr(aty, &tp, &format!("impl {}", tname));
                    }
                    for m in &imp.methods {
                        self.resolve_fn(m, &tp, Some(&tname));
                    }
                }
                Item::Import { .. }
                | Item::Macro(_)
                | Item::AttrDecl(_)
                | Item::ComptimeBlock(_)
                | Item::MacroCall { .. } => {}
            }
        }
    }

    fn resolve_fn(&mut self, f: &FnDecl, outer_tp: &BTreeSet<String>, impl_target: Option<&str>) {
        if f.is_evolution_lens_fn() {
            return;
        }
        let is_layer3_proof_fn = crate::checker::purity_ghost::is_erased_layer3_proof_fn(f);
        if is_layer3_proof_fn {
            return;
        }

        let fn_ctx = match impl_target {
            Some(t) => format!("{}.{}", t, f.name),
            None => f.name.clone(),
        };
        let mut tp = outer_tp.clone();
        for t in &f.type_params {
            tp.insert(t.clone());
        }
        let mut locals = BTreeSet::new();
        for p in &f.params {
            self.check_type_expr(&p.ty, &tp, &fn_ctx);
            if let Some(def) = &p.default {
                self.check_expr(def, &locals, &tp, f.span.file_id, &fn_ctx);
            }
            locals.insert(p.name.clone());
        }
        if let Some(rt) = &f.ret_ty {
            self.check_type_expr(rt, &tp, &fn_ctx);
        }
        for req in &f.requires {
            self.check_spec_expr(req, &locals, &tp, f.span.file_id, false, &fn_ctx);
        }
        for dec in &f.decreases {
            self.check_spec_expr(dec, &locals, &tp, f.span.file_id, false, &fn_ctx);
        }
        for ens in &f.ensures {
            self.check_spec_expr(ens, &locals, &tp, f.span.file_id, true, &fn_ctx);
        }
        let mut body_locals = locals;
        self.check_block(&f.body, &mut body_locals, &tp, f.span.file_id, &fn_ctx);
    }

    fn check_block(
        &mut self,
        blk: &Block,
        locals: &mut BTreeSet<String>,
        tp: &BTreeSet<String>,
        file_id: u32,
        fn_ctx: &str,
    ) {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let {
                    name, ty, value, ..
                } => {
                    if let Some(t) = ty {
                        self.check_type_expr(t, tp, fn_ctx);
                    }
                    self.check_expr(value, locals, tp, file_id, fn_ctx);
                    if name != "_" {
                        locals.insert(name.clone());
                    }
                }
                Stmt::LetTuple {
                    names, ty, value, ..
                } => {
                    if let Some(t) = ty {
                        self.check_type_expr(t, tp, fn_ctx);
                    }
                    self.check_expr(value, locals, tp, file_id, fn_ctx);
                    for n in names {
                        if n != "_" {
                            locals.insert(n.clone());
                        }
                    }
                }
                Stmt::LetRecord {
                    ty, fields, value, ..
                } => {
                    self.check_type_expr(ty, tp, fn_ctx);
                    self.check_expr(value, locals, tp, file_id, fn_ctx);
                    for (_, bname, _) in fields {
                        if bname != "_" {
                            locals.insert(bname.clone());
                        }
                    }
                }
                Stmt::Assign {
                    target,
                    value,
                    span,
                    ..
                } => {
                    self.check_expr(value, locals, tp, file_id, fn_ctx);
                    self.check_assign_target(target, locals, tp, file_id, *span, fn_ctx);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        self.check_expr(v, locals, tp, file_id, fn_ctx);
                    }
                }
                Stmt::Assert { cond, proof, .. } => {
                    if let Some(pblk) = proof {
                        let mut p_locals = locals.clone();
                        self.check_block(pblk, &mut p_locals, tp, file_id, fn_ctx);
                        self.check_expr(cond, &p_locals, tp, file_id, fn_ctx);
                    } else {
                        self.check_expr(cond, locals, tp, file_id, fn_ctx);
                    }
                }
                Stmt::Phase { target, body, span } => {
                    if !locals.contains(target) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined store variable `{}` in `phase({})` block in `{}`",
                                target, target, fn_ctx
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    let mut inner = locals.clone();
                    self.check_block(body, &mut inner, tp, file_id, fn_ctx);
                }
                Stmt::While {
                    cond,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    self.check_expr(cond, locals, tp, file_id, fn_ctx);
                    for inv in invariants {
                        self.check_spec_expr(inv, locals, tp, file_id, false, fn_ctx);
                    }
                    if let Some(dec) = decreases {
                        self.check_spec_expr(dec, locals, tp, file_id, false, fn_ctx);
                    }
                    let mut inner = locals.clone();
                    self.check_block(body, &mut inner, tp, file_id, fn_ctx);
                }
                Stmt::For {
                    binding,
                    iter,
                    step,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    self.check_expr(iter, locals, tp, file_id, fn_ctx);
                    if let Some(st) = step {
                        self.check_expr(st, locals, tp, file_id, fn_ctx);
                    }
                    let mut inner = locals.clone();
                    match binding {
                        ForBinding::Ident(v) => {
                            if v != "_" {
                                inner.insert(v.clone());
                            }
                        }
                        ForBinding::Tuple(vs) => {
                            for v in vs {
                                if v != "_" {
                                    inner.insert(v.clone());
                                }
                            }
                        }
                    }
                    for inv in invariants {
                        self.check_spec_expr(inv, &inner, tp, file_id, false, fn_ctx);
                    }
                    if let Some(dec) = decreases {
                        self.check_spec_expr(dec, &inner, tp, file_id, false, fn_ctx);
                    }
                    self.check_block(body, &mut inner, tp, file_id, fn_ctx);
                }
                Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                    let mut inner = locals.clone();
                    self.check_block(body, &mut inner, tp, file_id, fn_ctx);
                }
                Stmt::Break { value, .. } => {
                    if let Some(v) = value {
                        self.check_expr(v, locals, tp, file_id, fn_ctx);
                    }
                }
                Stmt::Continue { .. } => {}
                Stmt::Expr { expr, .. } => {
                    self.check_expr(expr, locals, tp, file_id, fn_ctx);
                }
            }
        }
        if let Some(tail) = &blk.tail {
            self.check_expr(tail, locals, tp, file_id, fn_ctx);
        }
    }

    fn check_assign_target(
        &mut self,
        target: &Expr,
        locals: &BTreeSet<String>,
        tp: &BTreeSet<String>,
        file_id: u32,
        span: Span,
        fn_ctx: &str,
    ) {
        match &target.kind {
            ExprKind::Ident(v) => {
                if !locals.contains(v) && !self.consts.contains(v) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("cannot assign to undefined variable `{}` in `{}`", v, fn_ctx),
                        span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            ExprKind::Field { target: obj, field } => {
                if let ExprKind::Ident(v) = &obj.kind {
                    if !locals.contains(v) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined variable `{}` in field assignment `{}.{}`",
                                v, v, field
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else {
                    self.check_expr(obj, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::Index {
                target: list_expr,
                index,
            } => {
                if let ExprKind::Ident(v) = &list_expr.kind {
                    if !locals.contains(v) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined variable `{}` in index assignment in `{}`",
                                v, fn_ctx
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else {
                    self.check_expr(list_expr, locals, tp, file_id, fn_ctx);
                }
                self.check_expr(index, locals, tp, file_id, fn_ctx);
            }
            _ => {
                self.check_expr(target, locals, tp, file_id, fn_ctx);
            }
        }
    }

    fn check_expr(
        &mut self,
        expr: &Expr,
        locals: &BTreeSet<String>,
        tp: &BTreeSet<String>,
        file_id: u32,
        fn_ctx: &str,
    ) {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::UnitValue { .. } => {}
            ExprKind::Ident(name) => {
                if !self.is_value_ident_resolved(name, locals, tp) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("undefined variable `{}` in `{}`", name, fn_ctx),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.check_expr(left, locals, tp, file_id, fn_ctx);
                self.check_expr(right, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::Try(inner)
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. } => {
                self.check_expr(inner, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
                self.check_type_expr(ty, tp, fn_ctx);
                self.check_expr(inner, locals, tp, file_id, fn_ctx);
            }
            ExprKind::MatchPred { scrutinee, .. } => {
                self.check_expr(scrutinee, locals, tp, file_id, fn_ctx);
            }
            ExprKind::GenericInst {
                expr: inner,
                type_args,
            } => {
                for ta in type_args {
                    self.check_type_expr(ta, tp, fn_ctx);
                }
                self.check_expr(inner, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Index { target, index } => {
                self.check_expr(target, locals, tp, file_id, fn_ctx);
                self.check_expr(index, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Range { start, end } => {
                self.check_expr(start, locals, tp, file_id, fn_ctx);
                self.check_expr(end, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Field { target, field } => {
                if field == "type" {
                    let is_local_val = matches!(&target.kind, ExprKind::Ident(n) if locals.contains(n));
                    if !is_local_val
                        && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(target)
                    {
                        self.check_type_expr(&ty, tp, fn_ctx);
                        return;
                    }
                    self.check_expr(target, locals, tp, file_id, fn_ctx);
                    return;
                }
                if let ExprKind::Ident(ename) = &target.kind {
                    if !locals.contains(ename) {
                        if self.enum_variants.contains(&format!("{}.{}", ename, field))
                            || self.enums.contains(ename)
                            || self.is_imported_ns(
                                if target.span.file_id != 0 {
                                    target.span.file_id
                                } else {
                                    file_id
                                },
                                ename,
                            )
                        {
                            return;
                        }
                    }
                }
                self.check_expr(target, locals, tp, file_id, fn_ctx);
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "reveal" {
                        return;
                    }
                }
                let skip_arg0 = matches!(
                    &callee.kind,
                    ExprKind::Ident(fname)
                        if matches!(fname.as_str(), "size_of" | "align_of" | "offset_of" | "c_fn_ptr")
                ) || matches!(
                    &callee.kind,
                    ExprKind::Field { target, field }
                        if field == "offset_of"
                            && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
                );
                // Check callee receiver (skipping static `Type.method` / `mod.fn` / direct `fn_name`)
                match &callee.kind {
                    ExprKind::Ident(_) => {}
                    ExprKind::GenericInst {
                        expr: inner,
                        type_args,
                    } => {
                        let is_offset_of_two = matches!(
                            &inner.kind,
                            ExprKind::Ident(n) if n == "offset_of" || n == "offset_of_c"
                        ) && type_args.len() == 2;
                        if is_offset_of_two {
                            self.check_type_expr(&type_args[0], tp, fn_ctx);
                        } else {
                            for ta in type_args {
                                self.check_type_expr(ta, tp, fn_ctx);
                            }
                        }
                        if let ExprKind::Field { target, .. } = &inner.kind {
                            let is_static = matches!(
                                &target.kind,
                                ExprKind::Ident(tname)
                                    if !locals.contains(tname)
                                        && (self.is_known_type(tname, tp)
                                            || self.is_imported_ns(
                                                if target.span.file_id != 0 { target.span.file_id } else { file_id },
                                                tname,
                                            ))
                            ) || matches!(
                                &target.kind,
                                ExprKind::GenericInst { expr: tinner, .. }
                                    if matches!(&tinner.kind, ExprKind::Ident(tname) if !locals.contains(tname) && self.is_known_type(tname, tp))
                            );
                            if !is_static {
                                self.check_expr(target, locals, tp, file_id, fn_ctx);
                            } else if let ExprKind::GenericInst { type_args: targs, .. } = &target.kind {
                                for ta in targs {
                                    self.check_type_expr(ta, tp, fn_ctx);
                                }
                            }
                        }
                    }
                    ExprKind::Field { target, field } => {
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            file_id
                        };
                        let is_static = matches!(
                            &target.kind,
                            ExprKind::Ident(tname)
                                if !locals.contains(tname)
                                    && (self.is_known_type(tname, tp)
                                        || self.enum_variants.contains(&format!("{}.{}", tname, field))
                                        || self.is_imported_ns(use_fid, tname))
                        ) || matches!(
                            &target.kind,
                            ExprKind::GenericInst { expr: tinner, .. }
                                if matches!(&tinner.kind, ExprKind::Ident(tname) if !locals.contains(tname) && self.is_known_type(tname, tp))
                        );
                        if !is_static {
                            self.check_expr(target, locals, tp, file_id, fn_ctx);
                        } else if let ExprKind::GenericInst { type_args: targs, .. } = &target.kind {
                            for ta in targs {
                                self.check_type_expr(ta, tp, fn_ctx);
                            }
                        }
                    }
                    _ => {
                        self.check_expr(callee, locals, tp, file_id, fn_ctx);
                    }
                }
                for (idx, a) in args.iter().enumerate() {
                    if idx == 0 && skip_arg0 {
                        continue;
                    }
                    self.check_expr(&a.value, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if !name.starts_with('.')
                    && !self.record_like.contains(name)
                    && !self.known_types.contains(name)
                    && !(name == "Self" && tp.contains("Self"))
                {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("unknown record type `{}` in `{}`", name, fn_ctx),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                for (_, fval) in fields {
                    self.check_expr(fval, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.check_expr(base, locals, tp, file_id, fn_ctx);
                for (_, fval) in fields {
                    self.check_expr(fval, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) => {
                for e in xs {
                    self.check_expr(e, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::Lambda {
                params,
                ret_ty,
                body,
            } => {
                let mut inner = locals.clone();
                for p in params {
                    if let Some(pty) = &p.ty {
                        self.check_type_expr(pty, tp, fn_ctx);
                    }
                    if p.name != "_" {
                        inner.insert(p.name.clone());
                    }
                }
                if let Some(rt) = ret_ty {
                    self.check_type_expr(rt, tp, fn_ctx);
                }
                self.check_expr(body, &inner, tp, file_id, fn_ctx);
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_expr(cond, locals, tp, file_id, fn_ctx);
                let mut then_locals = locals.clone();
                self.check_block(then_block, &mut then_locals, tp, file_id, fn_ctx);
                if let Some(eb) = else_branch {
                    self.check_expr(eb, locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_expr(scrutinee, locals, tp, file_id, fn_ctx);
                for arm in arms {
                    let mut arm_locals = locals.clone();
                    for pat in &arm.patterns {
                        crate::l0::collect_pattern_bindings(pat, &mut arm_locals);
                    }
                    if let Some(g) = &arm.guard {
                        self.check_expr(g, &arm_locals, tp, file_id, fn_ctx);
                    }
                    self.check_expr(&arm.body, &arm_locals, tp, file_id, fn_ctx);
                }
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) | ExprKind::Wrapping(blk) | ExprKind::Comptime(blk) => {
                let mut inner = locals.clone();
                self.check_block(blk, &mut inner, tp, file_id, fn_ctx);
            }
            ExprKind::Quantifier {
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
                ..
            } => {
                if let Some(vty) = var_ty {
                    self.check_type_expr(vty, tp, fn_ctx);
                } else {
                    self.check_expr(lo, locals, tp, file_id, fn_ctx);
                    self.check_expr(hi, locals, tp, file_id, fn_ctx);
                }
                let mut inner = locals.clone();
                inner.insert(var.clone());
                for t in triggers {
                    self.check_expr(t, &inner, tp, file_id, fn_ctx);
                }
                self.check_expr(body, &inner, tp, file_id, fn_ctx);
            }
            ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
        }
    }

    fn check_spec_expr(
        &mut self,
        expr: &Expr,
        locals: &BTreeSet<String>,
        tp: &BTreeSet<String>,
        file_id: u32,
        allow_result: bool,
        fn_ctx: &str,
    ) {
        if allow_result {
            let mut spec_locals = locals.clone();
            spec_locals.insert("result".into());
            self.check_expr(expr, &spec_locals, tp, file_id, fn_ctx);
        } else {
            self.check_expr(expr, locals, tp, file_id, fn_ctx);
        }
    }
}
