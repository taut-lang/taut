//! Compile-time non-interference checking and runtime erasure planning for `ghost` record fields.
//!
//! Design invariants:
//! - Ordinary `record` and `impl` declarations require zero extra annotations.
//! - Only opting into `ghost <field> <Type>` on a record field activates ghost checking and erasure.
//! - Information flow: `non-ghost -> ghost` is allowed (pure expressions only);
//!   `ghost -> non-ghost` (production branches, loops, non-ghost field/variable writes,
//!   production return values, effectful calls, runtime `assert`s) is statically rejected (`E0703`).
//! - Pure predicates referenced strictly in specification positions (`@verify.model_check` `invariants`,
//!   `witnesses`, `leads_to`, `requires`/`ensures`/`where`, `ghost { ... }`, `ghost fn`) that read
//!   ghost fields (such as `settled_reservation_never_reopens`) are automatically classified as
//!   specification-only ghost-observing functions: they execute inside shared-MIR model checking
//!   with ghost fields intact, cannot influence production code, and are erased from Cranelift/LLVM.

use crate::diag::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub use taut_syntax::{GhostErasurePlan, expr_references_ghost_field};

#[derive(Debug, Clone, Copy, Default)]
struct ExprInfo {
    ghost: bool,
    side_effect: bool,
}

impl ExprInfo {
    fn merge(self, other: Self) -> Self {
        Self {
            ghost: self.ghost || other.ghost,
            side_effect: self.side_effect || other.side_effect,
        }
    }
}

struct GhostAnalyzer<'a> {
    program: &'a Program,
    /// Record name -> ghost field names.
    ghost_fields: BTreeMap<String, BTreeSet<String>>,
    /// Whole `ghost record` / `ghost linear record` type names (0-byte erased at runtime).
    ghost_records: BTreeSet<String>,
    /// Field names that appear ONLY as ghost fields across the entire program
    /// (safe fallback when an expression's record type cannot be inferred through generics).
    ghost_only_field_names: BTreeSet<String>,
    /// Record name -> field name -> field type.
    record_field_tys: BTreeMap<String, BTreeMap<String, TypeExpr>>,
    /// Record name -> generic type param names (for substituting `Stmt::LetRecord` field types).
    record_type_params: BTreeMap<String, Vec<String>>,
    /// Type alias name -> underlying type.
    aliases: BTreeMap<String, TypeExpr>,
    /// Top-level function metadata.
    fns: BTreeMap<String, &'a FnDecl>,
    /// Inherent / interface impl method return types & purity: `(record_name, method_name)`.
    method_meta: BTreeMap<(String, String), (Option<TypeExpr>, bool)>,
    /// Functions referenced strictly as specification-only ghost observers.
    ghost_observing_fns: BTreeSet<String>,
    /// Functions referenced as `@verify.model_check` runtime entrypoints (`init`, `events`).
    modelcheck_runtime_fns: BTreeSet<String>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> GhostAnalyzer<'a> {
    fn new(program: &'a Program) -> Self {
        let mut ghost_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut ghost_records: BTreeSet<String> = BTreeSet::new();
        let mut non_ghost_field_names: BTreeSet<String> = BTreeSet::new();
        let mut all_ghost_field_names: BTreeSet<String> = BTreeSet::new();
        let mut record_field_tys: BTreeMap<String, BTreeMap<String, TypeExpr>> = BTreeMap::new();
        let mut record_type_params: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
        let mut fns: BTreeMap<String, &'a FnDecl> = BTreeMap::new();
        let mut method_meta: BTreeMap<(String, String), (Option<TypeExpr>, bool)> = BTreeMap::new();

        for item in &program.items {
            if let Item::Record(r) = item {
                if r.is_ghost {
                    ghost_records.insert(r.name.clone());
                }
            }
        }

        let is_builtin_or_declared_ghost_ty = |ty: &TypeExpr, grecs: &BTreeSet<String>| -> bool {
            if let TypeExpr::Named { name, .. } = ty {
                return matches!(
                    name.as_str(),
                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                ) || grecs.contains(name);
            }
            false
        };

        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    aliases.insert(ta.name.clone(), ta.base.clone());
                }
                Item::Record(r) => {
                    let mut ftys = BTreeMap::new();
                    for f in &r.fields {
                        ftys.insert(f.name.clone(), f.ty.clone());
                        if r.is_ghost
                            || f.is_ghost
                            || is_builtin_or_declared_ghost_ty(&f.ty, &ghost_records)
                        {
                            ghost_fields
                                .entry(r.name.clone())
                                .or_default()
                                .insert(f.name.clone());
                            all_ghost_field_names.insert(f.name.clone());
                        } else {
                            non_ghost_field_names.insert(f.name.clone());
                        }
                    }
                    record_field_tys.insert(r.name.clone(), ftys);
                    if !r.type_params.is_empty() {
                        record_type_params.insert(r.name.clone(), r.type_params.clone());
                    }
                }
                Item::Union(u) => {
                    for f in &u.fields {
                        non_ghost_field_names.insert(f.name.clone());
                    }
                }
                Item::Bitfield(b) => {
                    for f in &b.fields {
                        non_ghost_field_names.insert(f.name.clone());
                    }
                }
                Item::Fn(f) => {
                    fns.insert(f.name.clone(), f);
                }
                Item::Impl(imp) => {
                    let tname = base_type_name(&imp.target_ty);
                    for m in &imp.methods {
                        let ret = m.ret_ty.as_ref().map(|rt| {
                            if rt.display_name() == "Self" {
                                imp.target_ty.clone()
                            } else {
                                rt.clone()
                            }
                        });
                        let method_pure = m.is_pure && !m.params.iter().any(|p| p.is_inout);
                        method_meta.insert((tname.clone(), m.name.clone()), (ret, method_pure));
                    }
                }
                _ => {}
            }
        }

        let ghost_only_field_names: BTreeSet<String> = all_ghost_field_names
            .difference(&non_ghost_field_names)
            .cloned()
            .collect();

        Self {
            program,
            ghost_fields,
            ghost_records,
            ghost_only_field_names,
            record_field_tys,
            record_type_params,
            aliases,
            fns,
            method_meta,
            ghost_observing_fns: BTreeSet::new(),
            modelcheck_runtime_fns: BTreeSet::new(),
            diagnostics: Vec::new(),
        }
    }

    fn is_ghost_type(&self, ty: &TypeExpr) -> bool {
        let resolved = self.resolve_alias(ty);
        match resolved {
            TypeExpr::Named { name, .. } => {
                self.ghost_records.contains(&name)
                    || matches!(
                        name.as_str(),
                        "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                    )
            }
            _ => false,
        }
    }

    fn body_is_pure_tactic_proof(body: &Block) -> bool {
        body.tail.is_none()
            && !body.stmts.is_empty()
            && body
                .stmts
                .iter()
                .all(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. }))
    }

    fn ty_mentions_ghost(&self, ty: &TypeExpr) -> bool {
        self.is_ghost_type(ty)
            || match ty {
                TypeExpr::Named { args, .. } | TypeExpr::Dyn { args, .. } => args.iter().any(|a| self.ty_mentions_ghost(a)),
                TypeExpr::Tuple(es, _) => es.iter().any(|e| self.ty_mentions_ghost(e)),
                TypeExpr::Array { elem, .. } => self.ty_mentions_ghost(elem),
                TypeExpr::Fn { params, ret, .. } => params.iter().any(|p| self.ty_mentions_ghost(p)) || ret.as_ref().is_some_and(|r| self.ty_mentions_ghost(r)),
            }
    }

    fn fn_has_ghost_sig(&self, f: &FnDecl) -> bool {
        f.is_ghost
            || Self::body_is_pure_tactic_proof(&f.body)
            || f.params.iter().any(|p| self.ty_mentions_ghost(&p.ty))
            || f.ret_ty.as_ref().is_some_and(|r| self.ty_mentions_ghost(r))
    }

    fn has_any_ghost_fields(&self) -> bool {
        !self.ghost_fields.is_empty()
            || !self.ghost_records.is_empty()
            || self.fns.values().any(|f| self.fn_has_ghost_sig(f))
            || self.program.items.iter().any(|it| match it {
                Item::Impl(imp) => self.ty_mentions_ghost(&imp.target_ty) || imp.methods.iter().any(|m| self.fn_has_ghost_sig(m)),
                Item::Record(r) => r.fields.iter().any(|f| self.ty_mentions_ghost(&f.ty)),
                _ => false,
            })
    }

    fn resolve_alias(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if args.is_empty() {
                    if let Some(base) = self.aliases.get(name) {
                        cur = base.clone();
                        continue;
                    }
                }
            }
            break;
        }
        cur
    }

    fn resolve_record_name(&self, ty: &TypeExpr) -> Option<String> {
        let resolved = self.resolve_alias(ty);
        if let TypeExpr::Named { name, .. } = resolved {
            if self.record_field_tys.contains_key(&name) {
                return Some(name);
            }
        }
        None
    }

    fn is_ghost_field_access(
        &self,
        target: &Expr,
        field: &str,
        var_tys: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        if let Some(ty) = self.infer_ty(target, var_tys) {
            if let Some(rname) = self.resolve_record_name(&ty) {
                if self
                    .ghost_fields
                    .get(&rname)
                    .is_some_and(|fs| fs.contains(field))
                {
                    return Some(rname);
                }
                // Record type resolved and field is NOT a ghost field on this record.
                return None;
            }
        }
        // Conservative fallback when type couldn't be resolved through generic wrappers:
        // if `field` is uniquely a ghost field across all records in the program, treat it as ghost.
        if self.ghost_only_field_names.contains(field) {
            for (rname, fs) in &self.ghost_fields {
                if fs.contains(field) {
                    return Some(rname.clone());
                }
            }
        }
        None
    }

    fn infer_ty(&self, expr: &Expr, var_tys: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        match &expr.kind {
            ExprKind::Int(_) => Some(named_ty("Int")),
            ExprKind::Float(_) => Some(named_ty("Float")),
            ExprKind::Bool(_) => Some(named_ty("Bool")),
            ExprKind::Str(_) => Some(named_ty("Text")),
            ExprKind::Ident(name) => var_tys.get(name).cloned(),
            ExprKind::RecordLit { name, .. } => Some(named_ty(name)),
            ExprKind::Field { target, field } => {
                let tty = self.resolve_alias(&self.infer_ty(target, var_tys)?);
                let rname = self.resolve_record_name(&tty)?;
                let raw_fty = self.record_field_tys.get(&rname).and_then(|fs| fs.get(field))?;
                if let TypeExpr::Named { args, .. } = &tty
                    && !args.is_empty()
                    && let Some(tps) = self.record_type_params.get(&rname)
                {
                    let tp_map: BTreeMap<String, TypeExpr> =
                        tps.iter().cloned().zip(args.iter().cloned()).collect();
                    return Some(subst_type_params_in_ty(raw_fty, &tp_map));
                }
                Some(raw_fty.clone())
            }
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Ident(fname) => {
                    if fname == "Ok" && args.len() == 1 {
                        let inner = self
                            .infer_ty(&args[0].value, var_tys)
                            .unwrap_or_else(|| named_ty("Any"));
                        return Some(TypeExpr::Named {
                            name: "Result".into(),
                            version: None,
                            args: vec![inner, named_ty("Any")],
                            span: expr.span,
                        });
                    }
                    if fname == "Some" && args.len() == 1 {
                        let inner = self
                            .infer_ty(&args[0].value, var_tys)
                            .unwrap_or_else(|| named_ty("Any"));
                        return Some(TypeExpr::Named {
                            name: "Option".into(),
                            version: None,
                            args: vec![inner],
                            span: expr.span,
                        });
                    }
                    if fname == "replay" && !args.is_empty() {
                        if let Some(init_ty) = self.infer_ty(&args[0].value, var_tys) {
                            return Some(TypeExpr::Named {
                                name: "Result".into(),
                                version: None,
                                args: vec![init_ty, named_ty("Any")],
                                span: expr.span,
                            });
                        }
                    }
                    self.fns.get(fname).and_then(|f| f.ret_ty.clone())
                }
                ExprKind::Field { target, field } => {
                    if let Some(tty) = self.infer_ty(target, var_tys) {
                        let rname = base_type_name(&self.resolve_alias(&tty));
                        if let Some((ret, _)) = self.method_meta.get(&(rname, field.clone())) {
                            return ret.clone();
                        }
                    }
                    None
                }
                _ => None,
            },
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => then_block
                .tail
                .as_ref()
                .and_then(|t| self.infer_ty(t, var_tys))
                .or_else(|| else_branch.as_ref().and_then(|e| self.infer_ty(e, var_tys))),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                b.tail.as_ref().and_then(|t| self.infer_ty(t, var_tys))
            }
            ExprKind::Match { arms, .. } => arms
                .first()
                .and_then(|arm| self.infer_ty(&arm.body, var_tys)),
            ExprKind::Try(inner) => {
                let ity = self.infer_ty(inner, var_tys)?;
                match self.resolve_alias(&ity) {
                    TypeExpr::Named { name, args, .. }
                        if (name == "Result" || name == "Option") && !args.is_empty() =>
                    {
                        Some(args[0].clone())
                    }
                    _ => None,
                }
            }
            ExprKind::Cast { ty, .. } => Some(ty.clone()),
            _ => None,
        }
    }

    fn bind_pattern_types(
        &self,
        pat: &Pattern,
        scrut_ty: Option<&TypeExpr>,
        var_tys: &mut BTreeMap<String, TypeExpr>,
    ) {
        match pat {
            Pattern::Ident(name, _) => {
                if let Some(ty) = scrut_ty {
                    var_tys.insert(name.clone(), ty.clone());
                }
            }
            Pattern::Variant {
                name,
                binding: Some(b),
                ..
            } => {
                if let Some(sty) = scrut_ty {
                    let resolved = self.resolve_alias(sty);
                    if let TypeExpr::Named {
                        name: tname, args, ..
                    } = resolved
                    {
                        if (name == "Ok" && tname == "Result" && !args.is_empty())
                            || (name == "Some" && tname == "Option" && !args.is_empty())
                        {
                            var_tys.insert(b.clone(), args[0].clone());
                        } else if name == "Err" && tname == "Result" && args.len() >= 2 {
                            var_tys.insert(b.clone(), args[1].clone());
                        }
                    }
                }
            }
            Pattern::Tuple(ps, _) => {
                if let Some(sty) = scrut_ty {
                    if let TypeExpr::Tuple(elems, _) = self.resolve_alias(sty) {
                        for (p, ety) in ps.iter().zip(elems.iter()) {
                            self.bind_pattern_types(p, Some(ety), var_tys);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Classifies specification-only functions (`ghost fn` and `pure fn` predicates referenced in
    /// `@verify.model_check` invariants/witnesses/leads_to, contracts, or `ghost` blocks that observe
    /// ghost fields).
    fn classify_ghost_observing_fns(&mut self) {
        let mut spec_roots: BTreeSet<String> = BTreeSet::new();

        for item in &self.program.items {
            match item {
                Item::Fn(f) => {
                    if f.is_ghost || Self::body_is_pure_tactic_proof(&f.body) {
                        spec_roots.insert(f.name.clone());
                        self.ghost_observing_fns.insert(f.name.clone());
                    }
                    self.collect_model_check_attr_refs(&f.attrs, &mut spec_roots);
                    for req in &f.requires {
                        collect_called_fn_names_expr(req, &mut spec_roots);
                    }
                    for ens in &f.ensures {
                        collect_called_fn_names_expr(ens, &mut spec_roots);
                    }
                    collect_spec_calls_in_block(&f.body, &mut spec_roots);
                }
                Item::Impl(imp) => {
                    self.collect_model_check_attr_refs(&imp.attrs, &mut spec_roots);
                    for m in &imp.methods {
                        for req in &m.requires {
                            collect_called_fn_names_expr(req, &mut spec_roots);
                        }
                        for ens in &m.ensures {
                            collect_called_fn_names_expr(ens, &mut spec_roots);
                        }
                        collect_spec_calls_in_block(&m.body, &mut spec_roots);
                    }
                }
                Item::Record(r) => {
                    self.collect_model_check_attr_refs(&r.attrs, &mut spec_roots);
                    for w in &r.where_clauses {
                        collect_called_fn_names_expr(w, &mut spec_roots);
                    }
                    for f in &r.fields {
                        if let Some(p) = &f.predicate {
                            collect_called_fn_names_expr(p, &mut spec_roots);
                        }
                    }
                }
                _ => {}
            }
        }

        // Transitively expand pure specification helpers reachable from spec roots.
        let mut spec_reachable: BTreeSet<String> = BTreeSet::new();
        let mut worklist: Vec<String> = spec_roots.into_iter().collect();
        while let Some(name) = worklist.pop() {
            if !spec_reachable.insert(name.clone()) {
                continue;
            }
            if let Some(f) = self.fns.get(&name) {
                if f.is_pure || f.is_ghost || (!f.is_pub && !f.is_async && !f.params.iter().any(|p| p.is_inout)) {
                    let mut callees = BTreeSet::new();
                    collect_called_fn_names_block(&f.body, &mut callees);
                    for c in callees {
                        if !spec_reachable.contains(&c) {
                            worklist.push(c);
                        }
                    }
                }
            }
        }

        // Fixed point: any pure (or private non-inout) spec-reachable function (not `main`, not `@verify.model_check` init/events)
        // that reads a ghost field or calls another ghost-observing function is classified as
        // `ghost_observing_fns` (spec-only, erased from runtime codegen).
        loop {
            let mut changed = false;
            for name in &spec_reachable {
                if self.ghost_observing_fns.contains(name)
                    || name == "main"
                    || self.modelcheck_runtime_fns.contains(name)
                {
                    continue;
                }
                let Some(f) = self.fns.get(name).copied() else {
                    continue;
                };
                if !f.is_pure && (f.is_pub || f.is_async || f.params.iter().any(|p| p.is_inout)) {
                    continue;
                }
                if self.fn_reads_ghost_or_calls_observer(f) {
                    self.ghost_observing_fns.insert(name.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn collect_model_check_attr_refs(&mut self, attrs: &[Attr], spec_roots: &mut BTreeSet<String>) {
        for attr in attrs {
            if attr.name != "verify.model_check" {
                continue;
            }
            for arg in &attr.args {
                let Some(aname) = arg.key.as_deref() else {
                    continue;
                };
                match aname {
                    "init" | "events" => {
                        if let ExprKind::Ident(fn_name) = &arg.value.kind {
                            self.modelcheck_runtime_fns.insert(fn_name.clone());
                        }
                    }
                    "invariants" | "witnesses" => {
                        if let ExprKind::List(es) = &arg.value.kind {
                            for e in es {
                                if let ExprKind::Ident(fn_name) = &e.kind {
                                    spec_roots.insert(fn_name.clone());
                                }
                            }
                        } else if let ExprKind::Ident(fn_name) = &arg.value.kind {
                            spec_roots.insert(fn_name.clone());
                        }
                    }
                    "leads_to" => {
                        if let ExprKind::List(es) = &arg.value.kind {
                            for e in es {
                                if let ExprKind::Tuple(pair) = &e.kind {
                                    for elem in pair {
                                        if let ExprKind::Ident(fn_name) = &elem.kind {
                                            spec_roots.insert(fn_name.clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn fn_reads_ghost_or_calls_observer(&self, f: &FnDecl) -> bool {
        let mut var_tys = BTreeMap::new();
        for p in &f.params {
            var_tys.insert(p.name.clone(), p.ty.clone());
        }
        self.block_reads_ghost_or_calls_observer(&f.body, &mut var_tys)
    }

    fn block_reads_ghost_or_calls_observer(
        &self,
        block: &Block,
        var_tys: &mut BTreeMap<String, TypeExpr>,
    ) -> bool {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(value, var_tys) {
                        return true;
                    }
                    if let Some(t) = ty.clone().or_else(|| self.infer_ty(value, var_tys)) {
                        var_tys.insert(name.clone(), t);
                    }
                }
                Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(value, var_tys) {
                        return true;
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    // Writing to a ghost field (e.g. `next.ever_settled = ...`) does NOT make
                    // a function a ghost observer; reading a ghost field outside a ghost sink does.
                    if let ExprKind::Field { target: obj, field } = &target.kind {
                        if self.is_ghost_field_access(obj, field, var_tys).is_some() {
                            continue;
                        }
                    }
                    if self.expr_reads_ghost_or_calls_observer(target, var_tys)
                        || self.expr_reads_ghost_or_calls_observer(value, var_tys)
                    {
                        return true;
                    }
                }
                Stmt::Return { value, .. } => {
                    if value
                        .as_ref()
                        .is_some_and(|v| self.expr_reads_ghost_or_calls_observer(v, var_tys))
                    {
                        return true;
                    }
                }
                Stmt::Assert { cond, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(cond, var_tys) {
                        return true;
                    }
                }
                Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. } => {
                    let mut inner = var_tys.clone();
                    if self.block_reads_ghost_or_calls_observer(body, &mut inner) {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(cond, var_tys) {
                        return true;
                    }
                    let mut inner = var_tys.clone();
                    if self.block_reads_ghost_or_calls_observer(body, &mut inner) {
                        return true;
                    }
                }
                Stmt::For { iter, body, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(iter, var_tys) {
                        return true;
                    }
                    let mut inner = var_tys.clone();
                    if self.block_reads_ghost_or_calls_observer(body, &mut inner) {
                        return true;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if self.expr_reads_ghost_or_calls_observer(expr, var_tys) {
                        return true;
                    }
                }
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
            }
        }
        block
            .tail
            .as_ref()
            .is_some_and(|t| self.expr_reads_ghost_or_calls_observer(t, var_tys))
    }

    fn expr_reads_ghost_or_calls_observer(
        &self,
        expr: &Expr,
        var_tys: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        match &expr.kind {
            ExprKind::Field { target, field } => {
                self.is_ghost_field_access(target, field, var_tys).is_some()
                    || self.expr_reads_ghost_or_calls_observer(target, var_tys)
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if self.ghost_observing_fns.contains(fname) {
                        return true;
                    }
                }
                self.expr_reads_ghost_or_calls_observer(callee, var_tys)
                    || args
                        .iter()
                        .any(|a| self.expr_reads_ghost_or_calls_observer(&a.value, var_tys))
            }
            ExprKind::RecordLit { name, fields, .. } => fields.iter().any(|(fname, fval)| {
                let is_g = self
                    .ghost_fields
                    .get(name)
                    .is_some_and(|fs| fs.contains(fname));
                !is_g && self.expr_reads_ghost_or_calls_observer(fval, var_tys)
            }),
            ExprKind::Binary { left, right, .. } => {
                self.expr_reads_ghost_or_calls_observer(left, var_tys)
                    || self.expr_reads_ghost_or_calls_observer(right, var_tys)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Await(e)
            | ExprKind::Old(e)
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. } => {
                self.expr_reads_ghost_or_calls_observer(e, var_tys)
            }
            ExprKind::Index { target, index } => {
                self.expr_reads_ghost_or_calls_observer(target, var_tys)
                    || self.expr_reads_ghost_or_calls_observer(index, var_tys)
            }
            ExprKind::Range { start, end } => {
                self.expr_reads_ghost_or_calls_observer(start, var_tys)
                    || self.expr_reads_ghost_or_calls_observer(end, var_tys)
            }
            ExprKind::Lambda { body, .. } => self.expr_reads_ghost_or_calls_observer(body, var_tys),
            ExprKind::Tuple(es) | ExprKind::List(es) => es
                .iter()
                .any(|e| self.expr_reads_ghost_or_calls_observer(e, var_tys)),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let mut tv = var_tys.clone();
                self.expr_reads_ghost_or_calls_observer(cond, var_tys)
                    || self.block_reads_ghost_or_calls_observer(then_block, &mut tv)
                    || else_branch
                        .as_ref()
                        .is_some_and(|e| self.expr_reads_ghost_or_calls_observer(e, var_tys))
            }
            ExprKind::Match { scrutinee, arms } => {
                if self.expr_reads_ghost_or_calls_observer(scrutinee, var_tys) {
                    return true;
                }
                let sty = self.infer_ty(scrutinee, var_tys);
                for arm in arms {
                    let mut av = var_tys.clone();
                    for p in &arm.patterns {
                        self.bind_pattern_types(p, sty.as_ref(), &mut av);
                    }
                    if arm
                        .guard
                        .as_ref()
                        .is_some_and(|g| self.expr_reads_ghost_or_calls_observer(g, &av))
                        || self.expr_reads_ghost_or_calls_observer(&arm.body, &av)
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                let mut bv = var_tys.clone();
                self.block_reads_ghost_or_calls_observer(b, &mut bv)
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.expr_reads_ghost_or_calls_observer(lo, var_tys)
                    || self.expr_reads_ghost_or_calls_observer(hi, var_tys)
                    || self.expr_reads_ghost_or_calls_observer(body, var_tys)
            }
            _ => false,
        }
    }

    fn emit_e0703(&mut self, span: Span, msg: String, note: impl Into<String>) {
        self.diagnostics.push(Diagnostic {
            code: "E0703".into(),
            message: msg,
            span,
            notes: vec![note.into()],
            counterexample: BTreeMap::new(),
        });
    }

    fn check_all_production_fns(&mut self) {
        for item in &self.program.items {
            match item {
                Item::Fn(f) => {
                    if self.ghost_observing_fns.contains(&f.name) || f.is_ghost {
                        continue;
                    }
                    let mut var_tys = BTreeMap::new();
                    let mut tainted = BTreeSet::new();
                    for p in &f.params {
                        if self.is_ghost_type(&p.ty) {
                            tainted.insert(p.name.clone());
                        }
                        var_tys.insert(p.name.clone(), p.ty.clone());
                    }
                    let returns_unit_or_ghost = match &f.ret_ty {
                        None => true,
                        Some(rt) => base_type_name(rt) == "Unit" || self.is_ghost_type(rt),
                    };
                    let info = self.check_block(
                        &f.body,
                        &f.name,
                        &mut var_tys,
                        &mut tainted,
                        false,
                        false,
                    );
                    if info.ghost && !returns_unit_or_ghost {
                        let span = f.body.tail.as_ref().map(|t| t.span).unwrap_or(f.span);
                        self.emit_e0703(
                            span,
                            format!(
                                "ghost field value cannot escape via return value of production function `{}`",
                                f.name
                            ),
                            "ghost fields are erased from runtime layout and may only be read by ghost field updates, `ghost { ... }` blocks, or specification predicates (e.g. `@verify.model_check` invariants)",
                        );
                    }
                }
                Item::Impl(imp) => {
                    let tname = base_type_name(&imp.target_ty);
                    for m in &imp.methods {
                        if m.is_ghost {
                            continue;
                        }
                        let mut var_tys = BTreeMap::new();
                        let mut tainted = BTreeSet::new();
                        for p in &m.params {
                            let pty = if p.name == "self" || p.ty.display_name() == "Self" {
                                imp.target_ty.clone()
                            } else {
                                p.ty.clone()
                            };
                            if self.is_ghost_type(&pty) {
                                tainted.insert(p.name.clone());
                            }
                            var_tys.insert(p.name.clone(), pty);
                        }
                        let qname = format!("{}.{}", tname, m.name);
                        let returns_unit_or_ghost = match &m.ret_ty {
                            None => true,
                            Some(rt) => base_type_name(rt) == "Unit" || self.is_ghost_type(rt),
                        };
                        let info = self.check_block(
                            &m.body,
                            &qname,
                            &mut var_tys,
                            &mut tainted,
                            false,
                            false,
                        );
                        if info.ghost && !returns_unit_or_ghost {
                            let span = m.body.tail.as_ref().map(|t| t.span).unwrap_or(m.span);
                            self.emit_e0703(
                                span,
                                format!(
                                    "ghost field value cannot escape via return value of method `{}`",
                                    qname
                                ),
                                "ghost fields are erased from runtime layout and cannot affect production return values",
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn check_block(
        &mut self,
        block: &Block,
        fn_name: &str,
        var_tys: &mut BTreeMap<String, TypeExpr>,
        tainted: &mut BTreeSet<String>,
        pc_ghost: bool,
        in_ghost_sink: bool,
    ) -> ExprInfo {
        let mut block_side_effect = false;
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    span,
                    ..
                } => {
                    let vinfo =
                        self.check_expr(value, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                    block_side_effect |= vinfo.side_effect;
                    if let Some(t) = ty.clone().or_else(|| self.infer_ty(value, var_tys)) {
                        var_tys.insert(name.clone(), t);
                    }
                    if pc_ghost || in_ghost_sink || vinfo.ghost {
                        if vinfo.side_effect {
                            self.emit_e0703(
                                *span,
                                format!(
                                    "ghost-dependent binding `{}` in `{}` cannot perform runtime side effects",
                                    name, fn_name
                                ),
                                "ghost computations are erased at runtime and must be pure",
                            );
                        }
                        tainted.insert(name.clone());
                    } else {
                        tainted.remove(name);
                    }
                }
                Stmt::LetTuple {
                    names,
                    ty,
                    value,
                    span,
                    ..
                } => {
                    let vinfo =
                        self.check_expr(value, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                    block_side_effect |= vinfo.side_effect;
                    if let Some(TypeExpr::Tuple(elems, _)) = ty
                        .clone()
                        .or_else(|| self.infer_ty(value, var_tys))
                        .map(|t| self.resolve_alias(&t))
                    {
                        for (n, ety) in names.iter().zip(elems.iter()) {
                            var_tys.insert(n.clone(), ety.clone());
                        }
                    }
                    for n in names {
                        if pc_ghost || in_ghost_sink || vinfo.ghost {
                            if vinfo.side_effect {
                                self.emit_e0703(
                                    *span,
                                    format!(
                                        "ghost-dependent binding `{}` in `{}` cannot perform runtime side effects",
                                        n, fn_name
                                    ),
                                    "ghost computations are erased at runtime and must be pure",
                                );
                            }
                            tainted.insert(n.clone());
                        } else {
                            tainted.remove(n);
                        }
                    }
                }
                Stmt::LetRecord {
                    ty,
                    fields,
                    value,
                    span,
                    ..
                } => {
                    let vinfo =
                        self.check_expr(value, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                    block_side_effect |= vinfo.side_effect;
                    let resolved_pat_ty = self.resolve_alias(ty);
                    let inferred_val_ty = self.infer_ty(value, var_tys).map(|t| self.resolve_alias(&t));
                    let (rec_name, rec_args) = match (&resolved_pat_ty, &inferred_val_ty) {
                        (
                            TypeExpr::Named { name, args, .. },
                            Some(TypeExpr::Named { args: vargs, .. }),
                        ) if args.is_empty() && !vargs.is_empty() => {
                            (Some(name.clone()), vargs.clone())
                        }
                        (TypeExpr::Named { name, args, .. }, _) => {
                            (Some(name.clone()), args.clone())
                        }
                        (_, Some(TypeExpr::Named { name, args, .. })) => {
                            (Some(name.clone()), args.clone())
                        }
                        _ => (None, Vec::new()),
                    };
                    let tp_map: BTreeMap<String, TypeExpr> = rec_name
                        .as_deref()
                        .and_then(|rn| self.record_type_params.get(rn))
                        .map(|tps| {
                            tps.iter()
                                .cloned()
                                .zip(rec_args.iter().cloned())
                                .collect()
                        })
                        .unwrap_or_default();
                    for (fname, bname, _) in fields {
                        if bname == "_" {
                            continue;
                        }
                        let mut field_ghost = rec_name.as_deref().is_some_and(|rn| {
                            self.ghost_fields
                                .get(rn)
                                .is_some_and(|fs| fs.contains(fname))
                        });
                        if let Some(rn) = rec_name.as_deref()
                            && let Some(raw_fty) = self
                                .record_field_tys
                                .get(rn)
                                .and_then(|fs| fs.get(fname))
                        {
                            let fty = if tp_map.is_empty() {
                                raw_fty.clone()
                            } else {
                                subst_type_params_in_ty(raw_fty, &tp_map)
                            };
                            if self.is_ghost_type(&fty) {
                                field_ghost = true;
                            }
                            var_tys.insert(bname.clone(), fty);
                        }
                        if pc_ghost || in_ghost_sink || vinfo.ghost || field_ghost {
                            if vinfo.side_effect {
                                self.emit_e0703(
                                    *span,
                                    format!(
                                        "ghost-dependent binding `{}` in `{}` cannot perform runtime side effects",
                                        bname, fn_name
                                    ),
                                    "ghost computations are erased at runtime and must be pure",
                                );
                            }
                            tainted.insert(bname.clone());
                        } else {
                            tainted.remove(bname);
                        }
                    }
                }
                Stmt::Assign {
                    target,
                    value,
                    span,
                    ..
                } => {
                    // Case 1: assignment directly to a `ghost` record field (e.g. `next.ever_settled = ...`)
                    if let ExprKind::Field { target: obj, field } = &target.kind {
                        if self.is_ghost_field_access(obj, field, var_tys).is_some() {
                            let obj_info = self.check_expr(
                                obj,
                                fn_name,
                                var_tys,
                                tainted,
                                pc_ghost,
                                true,
                                false,
                            );
                            let val_info = self.check_expr(
                                value,
                                fn_name,
                                var_tys,
                                tainted,
                                pc_ghost,
                                true,
                                false,
                            );
                            if obj_info.side_effect || val_info.side_effect {
                                self.emit_e0703(
                                    *span,
                                    format!(
                                        "assignment to ghost field `{}` in `{}` cannot perform runtime side effects",
                                        field, fn_name
                                    ),
                                    "ghost field updates are erased at runtime and must remain pure (non-interference)",
                                );
                            }
                            continue;
                        }
                    }

                    // Case 2: assignment to an already ghost-only local variable
                    if let ExprKind::Ident(vname) = &target.kind {
                        if tainted.contains(vname) {
                            let val_info = self.check_expr(
                                value,
                                fn_name,
                                var_tys,
                                tainted,
                                pc_ghost,
                                true,
                                false,
                            );
                            if val_info.side_effect {
                                self.emit_e0703(
                                    *span,
                                    format!(
                                        "assignment to ghost-tainted local `{}` in `{}` cannot perform runtime side effects",
                                        vname, fn_name
                                    ),
                                    "ghost computations are erased at runtime and must remain pure",
                                );
                            }
                            continue;
                        }
                    }

                    // Case 3: production (non-ghost) write!
                    let target_desc = format_assign_target(target);
                    if pc_ghost || in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot influence write to non-ghost target `{}` in `{}`",
                                target_desc, fn_name
                            ),
                            "non-interference forbids ghost state from controlling or mutating runtime state",
                        );
                    }
                    let tinfo = self.check_target_indices(
                        target,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                    );
                    if tinfo.ghost {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost value cannot index or select non-ghost write target `{}` in `{}`",
                                target_desc, fn_name
                            ),
                            "non-interference forbids ghost state from controlling runtime memory writes",
                        );
                    }
                    let vinfo = self.check_expr(
                        value,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                        false,
                    );
                    if vinfo.ghost && !pc_ghost && !in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost value cannot be written to non-ghost target `{}` in `{}`",
                                target_desc, fn_name
                            ),
                            "ghost fields are erased from runtime layout; only ghost fields may depend on ghost state",
                        );
                    }
                    block_side_effect = true;
                }
                Stmt::Phase { body, .. } => {
                    let binfo = self.check_block(
                        body,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                    );
                    block_side_effect |= binfo.side_effect;
                }
                Stmt::Ghost { body, .. } => {
                    let mut gv = var_tys.clone();
                    let mut gt = tainted.clone();
                    let _ = self.check_block(body, fn_name, &mut gv, &mut gt, true, true);
                }
                Stmt::Defer { body, .. } => {
                    let mut dv = var_tys.clone();
                    let mut dt = tainted.clone();
                    let binfo =
                        self.check_block(body, fn_name, &mut dv, &mut dt, pc_ghost, in_ghost_sink);
                    block_side_effect |= binfo.side_effect;
                }
                Stmt::Return { value, span } => {
                    if pc_ghost || in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot influence `return` control flow in production function `{}`",
                                fn_name
                            ),
                            "non-interference forbids ghost state from altering runtime control flow",
                        );
                    }
                    if let Some(v) = value {
                        let vinfo = self.check_expr(
                            v,
                            fn_name,
                            var_tys,
                            tainted,
                            pc_ghost,
                            in_ghost_sink,
                            false,
                        );
                        block_side_effect |= vinfo.side_effect;
                        if vinfo.ghost && !pc_ghost && !in_ghost_sink {
                            self.emit_e0703(
                                *span,
                                format!(
                                    "ghost field value cannot escape via `return` in production function `{}`",
                                    fn_name
                                ),
                                "ghost fields are erased from runtime layout and cannot affect production return values",
                            );
                        }
                    }
                }
                Stmt::Break { span, value, .. } => {
                    if pc_ghost || in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot influence loop control flow (`break`/`continue`) in `{}`",
                                fn_name
                            ),
                            "non-interference forbids ghost state from altering runtime loop termination",
                        );
                    }
                    if let Some(v) = value {
                        let vinfo = self.check_expr(
                            v,
                            fn_name,
                            var_tys,
                            tainted,
                            pc_ghost,
                            in_ghost_sink,
                            false,
                        );
                        block_side_effect |= vinfo.side_effect;
                        if vinfo.ghost && !pc_ghost && !in_ghost_sink {
                            self.emit_e0703(
                                *span,
                                format!(
                                    "ghost field value cannot escape via `break` in production function `{}`",
                                    fn_name
                                ),
                                "ghost fields are erased from runtime layout and cannot affect production values",
                            );
                        }
                    }
                }
                Stmt::Continue { span, .. } => {
                    if pc_ghost || in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot influence loop control flow (`break`/`continue`) in `{}`",
                                fn_name
                            ),
                            "non-interference forbids ghost state from altering runtime loop termination",
                        );
                    }
                }
                Stmt::Assert { cond, proof, span } => {
                    if let Some(pblk) = proof {
                        // `assert P by { ... }` is statically verified and 0-byte erased at runtime
                        // (identical non-interference domain to `ghost { ... }`).
                        let mut gv = var_tys.clone();
                        let mut gt = tainted.clone();
                        let _ = self.check_block(pblk, fn_name, &mut gv, &mut gt, true, true);
                        let _ = self.check_expr(cond, fn_name, &gv, &gt, true, true, false);
                    } else if let ExprKind::Block(pblk) = &cond.kind {
                        // Scoped `assert { ...; P }` proof block is statically verified and 0-byte erased.
                        let mut gv = var_tys.clone();
                        let mut gt = tainted.clone();
                        let _ = self.check_block(pblk, fn_name, &mut gv, &mut gt, true, true);
                    } else {
                        let cinfo = self.check_expr(
                            cond,
                            fn_name,
                            var_tys,
                            tainted,
                            pc_ghost,
                            in_ghost_sink,
                            false,
                        );
                        if !in_ghost_sink {
                            block_side_effect = true;
                            if pc_ghost || cinfo.ghost {
                                self.emit_e0703(
                                    *span,
                                    format!(
                                        "runtime `assert` in `{}` cannot depend on a ghost field",
                                        fn_name
                                    ),
                                    "wrap ghost assertions in `ghost { assert ... }` or `assert P by { ... }`",
                                );
                            }
                        }
                    }
                }
                Stmt::While {
                    cond, body, span, ..
                } => {
                    let cinfo = self.check_expr(
                        cond,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                        false,
                    );
                    block_side_effect |= cinfo.side_effect;
                    if cinfo.ghost && !in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot control production `while` loop condition in `{}`",
                                fn_name
                            ),
                            "non-interference forbids ghost state from influencing production control flow",
                        );
                    }
                    let mut bv = var_tys.clone();
                    let mut bt = tainted.clone();
                    let binfo = self.check_block(
                        body,
                        fn_name,
                        &mut bv,
                        &mut bt,
                        pc_ghost || cinfo.ghost,
                        in_ghost_sink,
                    );
                    block_side_effect |= binfo.side_effect;
                }
                Stmt::For {
                    binding,
                    iter,
                    step,
                    body,
                    span,
                    ..
                } => {
                    if let Some(se) = step {
                        let sinfo = self.check_expr(
                            se,
                            fn_name,
                            var_tys,
                            tainted,
                            pc_ghost,
                            in_ghost_sink,
                            false,
                        );
                        block_side_effect |= sinfo.side_effect;
                    }
                    let iinfo = self.check_expr(
                        iter,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                        false,
                    );
                    block_side_effect |= iinfo.side_effect;
                    if iinfo.ghost && !in_ghost_sink {
                        self.emit_e0703(
                            *span,
                            format!(
                                "ghost field cannot control production `for` loop iterator in `{}`",
                                fn_name
                            ),
                            "non-interference forbids ghost state from influencing production control flow",
                        );
                    }
                    let mut bv = var_tys.clone();
                    let mut bt = tainted.clone();
                    match binding {
                        ForBinding::Ident(n) => {
                            if pc_ghost || iinfo.ghost {
                                bt.insert(n.clone());
                            } else {
                                bt.remove(n);
                            }
                        }
                        ForBinding::Tuple(ns) => {
                            for n in ns {
                                if pc_ghost || iinfo.ghost {
                                    bt.insert(n.clone());
                                } else {
                                    bt.remove(n);
                                }
                            }
                        }
                    }
                    let binfo = self.check_block(
                        body,
                        fn_name,
                        &mut bv,
                        &mut bt,
                        pc_ghost || iinfo.ghost,
                        in_ghost_sink,
                    );
                    block_side_effect |= binfo.side_effect;
                }
                Stmt::Expr { expr, .. } => {
                    let einfo = self.check_expr(
                        expr,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                        true,
                    );
                    block_side_effect |= einfo.side_effect;
                }
            }
        }

        if let Some(tail) = &block.tail {
            let tinfo = self.check_expr(
                tail,
                fn_name,
                var_tys,
                tainted,
                pc_ghost,
                in_ghost_sink,
                false,
            );
            ExprInfo {
                ghost: tinfo.ghost || pc_ghost,
                side_effect: block_side_effect || tinfo.side_effect,
            }
        } else {
            ExprInfo {
                ghost: false,
                side_effect: block_side_effect,
            }
        }
    }

    fn check_target_indices(
        &mut self,
        target: &Expr,
        fn_name: &str,
        var_tys: &BTreeMap<String, TypeExpr>,
        tainted: &BTreeSet<String>,
        pc_ghost: bool,
        in_ghost_sink: bool,
    ) -> ExprInfo {
        match &target.kind {
            ExprKind::Index { target: base, index } => {
                let b =
                    self.check_target_indices(base, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink);
                let i = self.check_expr(index, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                b.merge(i)
            }
            ExprKind::Field { target: base, .. } => {
                self.check_target_indices(base, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink)
            }
            _ => ExprInfo::default(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr(
        &mut self,
        expr: &Expr,
        fn_name: &str,
        var_tys: &BTreeMap<String, TypeExpr>,
        tainted: &BTreeSet<String>,
        pc_ghost: bool,
        in_ghost_sink: bool,
        is_stmt_pos: bool,
    ) -> ExprInfo {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::UnitValue { .. } => ExprInfo::default(),
            ExprKind::Ident(name) => ExprInfo {
                ghost: tainted.contains(name),
                side_effect: false,
            },
            ExprKind::Field { target, field } => {
                let base_info =
                    self.check_expr(target, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                let is_ghost_field = self.is_ghost_field_access(target, field, var_tys).is_some()
                    || self
                        .infer_ty(expr, var_tys)
                        .is_some_and(|fty| self.is_ghost_type(&fty));
                ExprInfo {
                    ghost: base_info.ghost || is_ghost_field,
                    side_effect: base_info.side_effect,
                }
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let is_whole_ghost = self.ghost_records.contains(name);
                let mut side_effect = false;
                let mut runtime_tainted = is_whole_ghost;
                for (fname, fval) in fields {
                    let is_g = is_whole_ghost
                        || self
                            .ghost_fields
                            .get(name)
                            .is_some_and(|fs| fs.contains(fname));
                    if is_g {
                        let fv =
                            self.check_expr(fval, fn_name, var_tys, tainted, pc_ghost, true, false);
                        if fv.side_effect {
                            self.emit_e0703(
                                fval.span,
                                format!(
                                    "initializer for ghost field `{}.{}` in `{}` cannot perform runtime side effects",
                                    name, fname, fn_name
                                ),
                                "ghost field initializers are erased at runtime and must remain pure",
                            );
                        }
                    } else {
                        let fv = self.check_expr(
                            fval,
                            fn_name,
                            var_tys,
                            tainted,
                            pc_ghost,
                            in_ghost_sink,
                            false,
                        );
                        side_effect |= fv.side_effect;
                        if fv.ghost {
                            if !in_ghost_sink {
                                self.emit_e0703(
                                    fval.span,
                                    format!(
                                        "ghost value cannot initialize non-ghost field `{}.{}` in `{}`",
                                        name, fname, fn_name
                                    ),
                                    "non-interference forbids ghost state from flowing into runtime record fields",
                                );
                            }
                            runtime_tainted = true;
                        }
                    }
                }
                ExprInfo {
                    ghost: runtime_tainted,
                    side_effect,
                }
            }
            ExprKind::Binary { op, left, right } => {
                let li = self.check_expr(left, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                let ri = self.check_expr(right, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                if matches!(op, BinOp::Eq | BinOp::Ne) && !in_ghost_sink {
                    if let Some(lty) = self.infer_ty(left, var_tys) {
                        if let Some(rname) = self.resolve_record_name(&lty) {
                            if self.ghost_fields.contains_key(&rname) {
                                self.emit_e0703(
                                    expr.span,
                                    format!(
                                        "production equality on record `{}` with ghost fields is forbidden in `{}`",
                                        rname, fn_name
                                    ),
                                    "ghost fields are erased at runtime; compare non-ghost fields explicitly in production code",
                                );
                            }
                        }
                    }
                }
                li.merge(ri)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::Old(e) => {
                self.check_expr(e, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false)
            }
            ExprKind::Await(e) => {
                let ei = self.check_expr(e, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                ExprInfo {
                    ghost: ei.ghost,
                    side_effect: true,
                }
            }
            ExprKind::Index { target, index } => {
                let ti =
                    self.check_expr(target, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                let ii =
                    self.check_expr(index, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                ti.merge(ii)
            }
            ExprKind::Range { start, end } => {
                let si =
                    self.check_expr(start, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                let ei = self.check_expr(end, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                si.merge(ei)
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                let mut acc = ExprInfo::default();
                for e in es {
                    acc = acc.merge(self.check_expr(
                        e,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink,
                        false,
                    ));
                }
                acc
            }
            ExprKind::Call { callee, args } => {
                let callee_decl = match &callee.kind {
                    ExprKind::Ident(cname) => self.fns.get(cname).copied(),
                    _ => None,
                };
                let is_reveal_call = matches!(&callee.kind, ExprKind::Ident(c) if c == "reveal");
                let is_ghost_view_ctor = match &callee.kind {
                    ExprKind::Field { target, .. } => {
                        let tname = match &target.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            ExprKind::GenericInst { expr, .. } => match &expr.kind {
                                ExprKind::Ident(n) => Some(n.as_str()),
                                _ => None,
                            },
                            _ => None,
                        };
                        matches!(
                            tname,
                            Some("GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset")
                        )
                    }
                    _ => false,
                };
                let mut arg_acc = ExprInfo::default();
                for (idx, a) in args.iter().enumerate() {
                    let param_is_ghost_ty = is_reveal_call
                        || callee_decl
                            .and_then(|f| f.params.get(idx))
                            .is_some_and(|p| self.is_ghost_type(&p.ty));
                    let ai = self.check_expr(
                        &a.value,
                        fn_name,
                        var_tys,
                        tainted,
                        pc_ghost,
                        in_ghost_sink || param_is_ghost_ty,
                        false,
                    );
                    if param_is_ghost_ty {
                        arg_acc.side_effect |= ai.side_effect;
                    } else {
                        arg_acc = arg_acc.merge(ai);
                    }
                }
                let (callee_name, is_pure_call, is_ghost_observer_call, receiver_info) =
                    match &callee.kind {
                        ExprKind::Ident(cname) => {
                            let is_obs = self.ghost_observing_fns.contains(cname);
                            let is_pure = is_obs
                                || is_reveal_call
                                || self.fns.get(cname).is_some_and(|f| {
                                    (f.is_pure || f.is_ghost)
                                        && !f.params.iter().any(|p| p.is_inout)
                                })
                                || is_pure_builtin_fn(cname);
                            (cname.clone(), is_pure, is_obs, ExprInfo::default())
                        }
                        ExprKind::Field { target, field } => {
                            let rinfo = if is_ghost_view_ctor {
                                ExprInfo {
                                    ghost: true,
                                    side_effect: false,
                                }
                            } else {
                                self.check_expr(
                                    target,
                                    fn_name,
                                    var_tys,
                                    tainted,
                                    pc_ghost,
                                    in_ghost_sink,
                                    false,
                                )
                            };
                            let is_pure = is_ghost_view_ctor
                                || if let Some(tty) = self.infer_ty(target, var_tys) {
                                    let rname = base_type_name(&self.resolve_alias(&tty));
                                    self.ghost_records.contains(&rname)
                                        || matches!(
                                            rname.as_str(),
                                            "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                        )
                                        || self
                                            .method_meta
                                            .get(&(rname, field.clone()))
                                            .is_some_and(|(_, p)| *p)
                                        || is_pure_collection_method(field)
                                } else {
                                    is_pure_collection_method(field)
                                };
                            (field.clone(), is_pure, false, rinfo)
                        }
                        _ => {
                            let ci = self.check_expr(
                                callee,
                                fn_name,
                                var_tys,
                                tainted,
                                pc_ghost,
                                in_ghost_sink,
                                false,
                            );
                            ("<call>".into(), false, false, ci)
                        }
                    };

                let combined = arg_acc.merge(receiver_info);
                if is_ghost_observer_call && !in_ghost_sink && is_stmt_pos {
                    self.emit_e0703(
                        expr.span,
                        format!(
                            "cannot call ghost-observing specification function `{}` in production code `{}`",
                            callee_name, fn_name
                        ),
                        "ghost-observing predicates are erased from runtime codegen and may only be used in verification/ghost contexts",
                    );
                }
                if !is_pure_call {
                    if in_ghost_sink || pc_ghost {
                        self.emit_e0703(
                            expr.span,
                            format!(
                                "ghost computation in `{}` cannot call non-pure function `{}`",
                                fn_name, callee_name
                            ),
                            "ghost code is erased at runtime and cannot invoke effectful functions",
                        );
                    } else if combined.ghost {
                        self.emit_e0703(
                            expr.span,
                            format!(
                                "ghost value cannot be passed to production/effectful function `{}` in `{}`",
                                callee_name, fn_name
                            ),
                            "non-interference forbids ghost values from reaching runtime side effects",
                        );
                    }
                }
                ExprInfo {
                    ghost: combined.ghost || is_ghost_observer_call,
                    side_effect: combined.side_effect || !is_pure_call,
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let cinfo =
                    self.check_expr(cond, fn_name, var_tys, tainted, pc_ghost, in_ghost_sink, false);
                if cinfo.ghost && !in_ghost_sink && is_stmt_pos {
                    self.emit_e0703(
                        expr.span,
                        format!(
                            "ghost field cannot influence production `if` branch in `{}`",
                            fn_name
                        ),
                        "non-interference forbids ghost state from controlling production branches; wrap ghost-only logic in `ghost { ... }` or compute directly inside a ghost field update",
                    );
                }
                let branch_pc_ghost = pc_ghost || cinfo.ghost;
                let mut tv = var_tys.clone();
                let mut tt = tainted.clone();
                let tinfo =
                    self.check_block(then_block, fn_name, &mut tv, &mut tt, branch_pc_ghost, in_ghost_sink);
                let einfo = if let Some(eb) = else_branch {
                    self.check_expr(
                        eb,
                        fn_name,
                        var_tys,
                        tainted,
                        branch_pc_ghost,
                        in_ghost_sink,
                        is_stmt_pos,
                    )
                } else {
                    ExprInfo::default()
                };
                ExprInfo {
                    ghost: cinfo.ghost || tinfo.ghost || einfo.ghost,
                    side_effect: cinfo.side_effect || tinfo.side_effect || einfo.side_effect,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sinfo = self.check_expr(
                    scrutinee,
                    fn_name,
                    var_tys,
                    tainted,
                    pc_ghost,
                    in_ghost_sink,
                    false,
                );
                if sinfo.ghost && !in_ghost_sink && is_stmt_pos {
                    self.emit_e0703(
                        expr.span,
                        format!(
                            "ghost field cannot influence production `match` branch in `{}`",
                            fn_name
                        ),
                        "non-interference forbids ghost state from controlling production `match` branches",
                    );
                }
                let sty = self.infer_ty(scrutinee, var_tys);
                let mut acc = sinfo;
                for arm in arms {
                    let mut av = var_tys.clone();
                    let mut at = tainted.clone();
                    for p in &arm.patterns {
                        self.bind_pattern_types(p, sty.as_ref(), &mut av);
                        if sinfo.ghost {
                            bind_pattern_taint(p, &mut at);
                        } else {
                            clear_pattern_taint(p, &mut at);
                        }
                    }
                    let ginfo = if let Some(g) = &arm.guard {
                        let gi = self.check_expr(
                            g,
                            fn_name,
                            &av,
                            &at,
                            pc_ghost || sinfo.ghost,
                            in_ghost_sink,
                            false,
                        );
                        if gi.ghost && !in_ghost_sink && is_stmt_pos {
                            self.emit_e0703(
                                g.span,
                                format!(
                                    "ghost field cannot influence production `match` guard in `{}`",
                                    fn_name
                                ),
                                "non-interference forbids ghost state from controlling production branches",
                            );
                        }
                        gi
                    } else {
                        ExprInfo::default()
                    };
                    let arm_pc = pc_ghost || sinfo.ghost || ginfo.ghost;
                    let binfo = self.check_expr(
                        &arm.body,
                        fn_name,
                        &av,
                        &at,
                        arm_pc,
                        in_ghost_sink,
                        is_stmt_pos,
                    );
                    acc = acc.merge(ginfo).merge(binfo);
                }
                acc
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                let mut bv = var_tys.clone();
                let mut bt = tainted.clone();
                self.check_block(b, fn_name, &mut bv, &mut bt, pc_ghost, in_ghost_sink)
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut lv = var_tys.clone();
                let mut lt = tainted.clone();
                for p in params {
                    if let Some(ty) = &p.ty {
                        lv.insert(p.name.clone(), ty.clone());
                    }
                    lt.remove(&p.name);
                }
                let bi = self.check_expr(body, fn_name, &lv, &lt, pc_ghost, in_ghost_sink, false);
                if bi.ghost && !in_ghost_sink {
                    self.emit_e0703(
                        expr.span,
                        format!(
                            "lambda inside production function `{}` cannot return a ghost value",
                            fn_name
                        ),
                        "ghost fields are erased from runtime layout and cannot escape through closures",
                    );
                }
                ExprInfo {
                    ghost: false,
                    side_effect: false,
                }
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                let l = self.check_expr(lo, fn_name, var_tys, tainted, pc_ghost, true, false);
                let h = self.check_expr(hi, fn_name, var_tys, tainted, pc_ghost, true, false);
                let b = self.check_expr(body, fn_name, var_tys, tainted, pc_ghost, true, false);
                ExprInfo {
                    ghost: true,
                    side_effect: l.side_effect || h.side_effect || b.side_effect,
                }
            }
            _ => ExprInfo::default(),
        }
    }
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    }
}

fn base_type_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        _ => ty.display_name(),
    }
}

fn format_assign_target(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Field { target, field } => {
            format!("{}.{}", format_assign_target(target), field)
        }
        ExprKind::Index { target, .. } => format!("{}[..]", format_assign_target(target)),
        _ => "<target>".into(),
    }
}

fn is_pure_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "Ok"
            | "Err"
            | "Some"
            | "None"
            | "len"
            | "abs"
            | "min"
            | "max"
            | "push"
            | "size_of"
            | "align_of"
            | "offset_of"
    )
}

fn is_pure_collection_method(method: &str) -> bool {
    matches!(
        method,
        "len" | "is_empty" | "contains" | "get" | "get_or" | "items" | "keys" | "values" | "clone"
    )
}

fn bind_pattern_taint(pat: &Pattern, tainted: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n, _) => {
            tainted.insert(n.clone());
        }
        Pattern::Variant {
            binding: Some(b), ..
        } => {
            tainted.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                bind_pattern_taint(p, tainted);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                bind_pattern_taint(p, tainted);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                tainted.insert(name.clone());
            }
            bind_pattern_taint(pat, tainted);
        }
        _ => {}
    }
}

fn clear_pattern_taint(pat: &Pattern, tainted: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n, _) => {
            tainted.remove(n);
        }
        Pattern::Variant {
            binding: Some(b), ..
        } => {
            tainted.remove(b);
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                clear_pattern_taint(p, tainted);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                clear_pattern_taint(p, tainted);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            tainted.remove(name);
            clear_pattern_taint(pat, tainted);
        }
        _ => {}
    }
}

fn collect_spec_calls_in_block(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Ghost { body, .. } => collect_called_fn_names_block(body, out),
            Stmt::While {
                invariants,
                decreases,
                body,
                ..
            }
            | Stmt::For {
                invariants,
                decreases,
                body,
                ..
            } => {
                for inv in invariants {
                    collect_called_fn_names_expr(inv, out);
                }
                if let Some(d) = decreases {
                    collect_called_fn_names_expr(d, out);
                }
                collect_spec_calls_in_block(body, out);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_spec_calls_in_block(body, out);
            }
            Stmt::Expr { expr, .. } => collect_spec_calls_in_expr(expr, out),
            _ => {}
        }
    }
    if let Some(t) = &block.tail {
        collect_spec_calls_in_expr(t, out);
    }
}

fn collect_spec_calls_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_spec_calls_in_block(then_block, out);
            if let Some(e) = else_branch {
                collect_spec_calls_in_expr(e, out);
            }
        }
        ExprKind::Match { arms, .. } => {
            for a in arms {
                collect_spec_calls_in_expr(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_spec_calls_in_block(b, out);
        }
        _ => {}
    }
}

fn collect_called_fn_names_block(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                collect_called_fn_names_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_called_fn_names_expr(target, out);
                collect_called_fn_names_expr(value, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_called_fn_names_expr(v, out);
                }
            }
            Stmt::Assert { cond, .. } => collect_called_fn_names_expr(cond, out),
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_called_fn_names_block(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_called_fn_names_expr(cond, out);
                collect_called_fn_names_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_called_fn_names_expr(iter, out);
                collect_called_fn_names_block(body, out);
            }
            Stmt::Expr { expr, .. } => collect_called_fn_names_expr(expr, out),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &block.tail {
        collect_called_fn_names_expr(t, out);
    }
}

fn collect_called_fn_names_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(name) = &callee.kind {
                out.insert(name.clone());
            }
            collect_called_fn_names_expr(callee, out);
            for a in args {
                collect_called_fn_names_expr(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_called_fn_names_expr(left, out);
            collect_called_fn_names_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => collect_called_fn_names_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_called_fn_names_expr(target, out);
            collect_called_fn_names_expr(index, out);
        }
        ExprKind::Range { start, end } => {
            collect_called_fn_names_expr(start, out);
            collect_called_fn_names_expr(end, out);
        }
        ExprKind::Lambda { body, .. } => collect_called_fn_names_expr(body, out),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_called_fn_names_expr(v, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_called_fn_names_expr(e, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_called_fn_names_expr(cond, out);
            collect_called_fn_names_block(then_block, out);
            if let Some(e) = else_branch {
                collect_called_fn_names_expr(e, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_called_fn_names_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_called_fn_names_expr(g, out);
                }
                collect_called_fn_names_expr(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_called_fn_names_block(b, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_called_fn_names_expr(lo, out);
            collect_called_fn_names_expr(hi, out);
            collect_called_fn_names_expr(body, out);
        }
        _ => {}
    }
}

fn subst_type_params_in_ty(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    match ty {
        TypeExpr::Named { name, version, args, span } => {
            if args.is_empty() && let Some(rep) = subst.get(name) { return rep.clone(); }
            TypeExpr::Named { name: name.clone(), version: version.clone(), args: args.iter().map(|a| subst_type_params_in_ty(a, subst)).collect(), span: *span }
        }
        TypeExpr::Dyn { interface, args, span } => TypeExpr::Dyn { interface: interface.clone(), args: args.iter().map(|a| subst_type_params_in_ty(a, subst)).collect(), span: *span },
        TypeExpr::Tuple(es, span) => TypeExpr::Tuple(es.iter().map(|e| subst_type_params_in_ty(e, subst)).collect(), *span),
        TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn { params: params.iter().map(|p| subst_type_params_in_ty(p, subst)).collect(), ret: ret.as_ref().map(|r| Box::new(subst_type_params_in_ty(r, subst))), effects: effects.clone(), contract: contract.clone(), span: *span },
        TypeExpr::Array { elem, len, span } => TypeExpr::Array { elem: Box::new(subst_type_params_in_ty(elem, subst)), len: *len, span: *span },
    }
}

/// Runs compile-time ghost field non-interference checking once and returns both diagnostics
/// and the verified runtime erasure plan (attached to `VerifiedHir.ghost_plan` when diagnostics are empty).
pub fn analyze_ghost_fields(program: &Program) -> (Vec<Diagnostic>, GhostErasurePlan) {
    let mut analyzer = GhostAnalyzer::new(program);
    if !analyzer.has_any_ghost_fields() {
        return (Vec::new(), GhostErasurePlan::default());
    }
    analyzer.classify_ghost_observing_fns();
    analyzer.check_all_production_fns();
    let plan = GhostErasurePlan {
        ghost_fields: analyzer.ghost_fields,
        ghost_records: analyzer.ghost_records,
        erased_spec_fns: analyzer.ghost_observing_fns,
    };
    (analyzer.diagnostics, plan)
}

/// Runs compile-time ghost field non-interference checking across the program.
pub fn check_ghost_field_non_interference(program: &Program) -> Vec<Diagnostic> {
    analyze_ghost_fields(program).0
}

/// Validates ghost field non-interference (fail-closed) and returns the exact runtime erasure plan
/// shared by Cranelift JIT, LLVM AOT, and Wasm codegen.
pub fn collect_ghost_erasure_plan(program: &Program) -> Result<GhostErasurePlan, String> {
    let (diags, plan) = analyze_ghost_fields(program);
    if let Some(first) = diags.first() {
        return Err(format!(
            "[{}] {} (line {})",
            first.code, first.message, first.span.line
        ));
    }
    Ok(plan)
}
