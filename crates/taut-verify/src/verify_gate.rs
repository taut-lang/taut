//! `D-72` Anti-Capability-Theatre Enforcement (`E0823` & `E0763`):
//!
//! 1. **Anti-Mint-and-Consume `@linear` Theatre (`E0823`)**:
//!    Prevents non-`@verify.gate`, non-`@test` functions from bypassing cross-phase typestate
//!    enforcement by directly constructing a `@linear record` literal (`Tok { ... }`) and consuming
//!    it inside the same function without the token crossing a function return/parameter boundary.
//!
//! 2. **`@verify.gate` & `@verify.requires_gate(...)` CFG Dominance (`E0763`)**:
//!    Statically verifies via a sound forward must-dominate dataflow pass that every reachable
//!    non-test production path reaching a call to a `@verify.requires_gate(G)` sink is dominated
//!    by a verified call to `@verify.gate` function `G` (respecting `Bool`, `Result`/`Option`,
//!    short-circuit `&&`/`||`, `if`/`else`, `match`, loops, early exits, and transitive caller
//!    `@verify.requires_gate(G)` propagation, while rejecting deferred gates on entrypoints).

use crate::checker::{Diagnostic, ProofRecord, ProofTier};
use crate::verify_gate_linear::LinearTheatreChecker;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Result of running the `D-72` anti-theatre and gate dominance audit over a program.
#[derive(Debug, Default)]
pub struct D72AuditReport {
    pub diagnostics: Vec<Diagnostic>,
    pub proofs: Vec<ProofRecord>,
}

/// Strip package mangling prefix (`__p12__foo` -> `foo`).
pub(crate) fn strip_pkg_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p")
        && let Some(idx) = rest.find("__")
        && rest[..idx].chars().all(|c| c.is_ascii_digit())
    {
        return &rest[idx + 2..];
    }
    name
}

/// Strip method mangling prefix (`__m__Type__method` -> `Type.method`) for diagnostics.
pub(crate) fn pretty_fn_name(canon: &str) -> String {
    let s = strip_pkg_prefix(canon);
    if let Some(rest) = s.strip_prefix("__m__")
        && let Some((ty, meth)) = rest.split_once("__")
    {
        return format!("{}.{}", strip_pkg_prefix(ty), meth);
    }
    s.to_string()
}

fn is_std_file(program: &Program, fid: u32) -> bool {
    program
        .source_files
        .get(fid as usize)
        .map(|p| {
            p.starts_with("std/")
                || p.starts_with("std\\")
                || p.contains("/std/")
                || p.contains("\\std\\")
                || p.starts_with("<virtual:std.")
        })
        .unwrap_or(false)
}

fn impl_target_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        _ => ty.display_name(),
    }
}

fn has_attr(attrs: &[Attr], canon: &str) -> bool {
    attrs.iter().any(|a| a.name == canon)
}

fn is_test_or_bench_fn(f: &FnDecl) -> bool {
    f.is_test || has_attr(&f.attrs, "test") || has_attr(&f.attrs, "bench")
}

fn is_entrypoint_fn(f: &FnDecl) -> bool {
    strip_pkg_prefix(&f.name) == "main"
        || has_attr(&f.attrs, "ffi.export")
        || has_attr(&f.attrs, "codegen.used")
        || has_attr(&f.attrs, "gpu.kernel")
}

fn flatten_dotted_expr(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Str(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let pfx = flatten_dotted_expr(target)?;
            Some(format!("{}.{}", pfx, field))
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GateReturnKind {
    Bool,
    Fallible,
    Always,
}

#[derive(Debug, Clone)]
pub(crate) struct FnMeta {
    pub(crate) pkg_id: u32,
    pub(crate) is_gate: bool,
    pub(crate) is_borrow_fn: bool,
    pub(crate) is_entrypoint: bool,
    pub(crate) is_test: bool,
    pub(crate) is_std: bool,
    pub(crate) has_self: bool,
    pub(crate) self_is_inout: bool,
    pub(crate) param_is_inout: Vec<bool>,
    ret_kind: GateReturnKind,
}

pub(crate) struct ProgramRegistry {
    pub(crate) fns: BTreeMap<String, FnMeta>,
    by_pkg_short: BTreeMap<(u32, String), String>,
    by_short: BTreeMap<String, Vec<String>>,
    pub(crate) by_type_method: BTreeMap<(String, String), String>,
    pub(crate) linear_records: BTreeSet<String>,
    enum_variants: BTreeSet<String>,
    /// Canonical fn name -> required canonical gate fn names + attribute span.
    required_gates: BTreeMap<String, Vec<(String, Span)>>,
}

impl ProgramRegistry {
    fn build(program: &Program, diags: &mut Vec<Diagnostic>) -> Self {
        let mut reg = Self {
            fns: BTreeMap::new(),
            by_pkg_short: BTreeMap::new(),
            by_short: BTreeMap::new(),
            by_type_method: BTreeMap::new(),
            linear_records: BTreeSet::new(),
            enum_variants: BTreeSet::new(),
            required_gates: BTreeMap::new(),
        };

        // Builtin enum variant constructors.
        for v in ["Some", "None", "Ok", "Err", "Option.Some", "Option.None", "Result.Ok", "Result.Err"] {
            reg.enum_variants.insert(v.to_string());
        }

        for item in &program.items {
            match item {
                Item::Record(r) if r.is_linear => {
                    reg.linear_records.insert(r.name.clone());
                    reg.linear_records
                        .insert(strip_pkg_prefix(&r.name).to_string());
                }
                Item::Enum(e) => {
                    let eshort = strip_pkg_prefix(&e.name);
                    for v in &e.variants {
                        reg.enum_variants.insert(v.name.clone());
                        reg.enum_variants.insert(format!("{}.{}", e.name, v.name));
                        reg.enum_variants.insert(format!("{}.{}", eshort, v.name));
                    }
                }
                _ => {}
            }
        }

        // First pass: register all functions and methods.
        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    let pkg_id = program
                        .file_packages
                        .get(f.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    reg.register_fn(program, f, &f.name, None, pkg_id, diags);
                }
                Item::Impl(imp) => {
                    let pkg_id = program
                        .file_packages
                        .get(imp.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    let target_name = impl_target_name(&imp.target_ty);
                    let target_short = strip_pkg_prefix(&target_name).to_string();
                    for m in &imp.methods {
                        let canon = format!("__m__{}__{}", target_name, m.name);
                        reg.register_fn(program, m, &canon, Some(&target_short), pkg_id, diags);
                        reg.by_type_method
                            .insert((target_name.clone(), m.name.clone()), canon.clone());
                        reg.by_type_method
                            .entry((target_short.clone(), m.name.clone()))
                            .or_insert(canon);
                    }
                }
                _ => {}
            }
        }

        // Second pass: resolve and validate `@verify.requires_gate(...)` declarations.
        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    let pkg_id = program
                        .file_packages
                        .get(f.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    reg.collect_requires_gate(f, &f.name, pkg_id, diags);
                }
                Item::Impl(imp) => {
                    let pkg_id = program
                        .file_packages
                        .get(imp.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    let target_name = impl_target_name(&imp.target_ty);
                    for m in &imp.methods {
                        let canon = format!("__m__{}__{}", target_name, m.name);
                        reg.collect_requires_gate(m, &canon, pkg_id, diags);
                    }
                }
                _ => {}
            }
        }

        reg
    }

    fn classify_ret_kind(ret_ty: &Option<TypeExpr>) -> GateReturnKind {
        let Some(rt) = ret_ty else {
            return GateReturnKind::Always;
        };
        match rt {
            TypeExpr::Named { name, .. } => match strip_pkg_prefix(name) {
                "Bool" => GateReturnKind::Bool,
                "Result" | "Option" => GateReturnKind::Fallible,
                _ => GateReturnKind::Always,
            },
            _ => GateReturnKind::Always,
        }
    }

    fn register_fn(
        &mut self,
        program: &Program,
        f: &FnDecl,
        canon: &str,
        owner_short: Option<&str>,
        pkg_id: u32,
        diags: &mut Vec<Diagnostic>,
    ) {
        let mut is_gate = false;
        for a in &f.attrs {
            if a.name == "verify.gate" {
                is_gate = true;
                if !a.args.is_empty() {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate` on `{}` takes no arguments",
                            pretty_fn_name(canon)
                        ),
                        span: a.span,
                        notes: vec!["write `@verify.gate` with no parentheses".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }

        let has_self = f.params.first().is_some_and(|p| p.name == "self");
        let self_is_inout = has_self && f.params[0].is_inout;
        let param_is_inout: Vec<bool> = f.params.iter().map(|p| p.is_inout).collect();
        let meta = FnMeta {
            pkg_id,
            is_gate,
            is_borrow_fn: has_attr(&f.attrs, "mem.borrow"),
            is_entrypoint: owner_short.is_none() && is_entrypoint_fn(f),
            is_test: is_test_or_bench_fn(f),
            is_std: is_std_file(program, f.span.file_id),
            has_self,
            self_is_inout,
            param_is_inout,
            ret_kind: Self::classify_ret_kind(&f.ret_ty),
        };
        self.fns.insert(canon.to_string(), meta);
        if owner_short.is_none() {
            let short = strip_pkg_prefix(canon).to_string();
            self.by_pkg_short
                .insert((pkg_id, short.clone()), canon.to_string());
            self.by_short
                .entry(short)
                .or_default()
                .push(canon.to_string());
        }
    }

    fn resolve_fn_ref(&self, raw: &str, caller_pkg: u32) -> Option<String> {
        if self.fns.contains_key(raw) {
            return Some(raw.to_string());
        }
        if let Some(canon) = self.by_pkg_short.get(&(caller_pkg, raw.to_string())) {
            return Some(canon.clone());
        }
        if let Some((lhs, rhs)) = raw.rsplit_once('.') {
            let lhs_short = strip_pkg_prefix(lhs.rsplit('.').next().unwrap_or(lhs));
            if let Some(canon) = self
                .by_type_method
                .get(&(lhs.to_string(), rhs.to_string()))
                .or_else(|| {
                    self.by_type_method
                        .get(&(lhs_short.to_string(), rhs.to_string()))
                })
            {
                return Some(canon.clone());
            }
            // Module-qualified free function `mod_alias.fn_name`
            if let Some(cands) = self.by_short.get(rhs) {
                if let Some(g) = cands
                    .iter()
                    .find(|c| self.fns.get(*c).is_some_and(|m| m.is_gate))
                {
                    return Some(g.clone());
                }
                if cands.len() == 1 {
                    return Some(cands[0].clone());
                }
            }
        }
        let short = strip_pkg_prefix(raw);
        if let Some(cands) = self.by_short.get(short) {
            if let Some(same_pkg) = cands
                .iter()
                .find(|c| self.fns.get(*c).is_some_and(|m| m.pkg_id == caller_pkg))
            {
                return Some(same_pkg.clone());
            }
            if cands.len() == 1 {
                return Some(cands[0].clone());
            }
            if let Some(g) = cands
                .iter()
                .find(|c| self.fns.get(*c).is_some_and(|m| m.is_gate))
            {
                return Some(g.clone());
            }
        }
        None
    }

    fn collect_requires_gate(
        &mut self,
        f: &FnDecl,
        canon: &str,
        pkg_id: u32,
        diags: &mut Vec<Diagnostic>,
    ) {
        let mut reqs: Vec<(String, Span)> = Vec::new();
        for a in &f.attrs {
            if a.name != "verify.requires_gate" {
                continue;
            }
            if a.args.is_empty() {
                diags.push(Diagnostic {
                    code: "E0763".into(),
                    message: format!(
                        "`@verify.requires_gate` on `{}` requires at least one `@verify.gate` function name",
                        pretty_fn_name(canon)
                    ),
                    span: a.span,
                    notes: vec!["example: `@verify.requires_gate(check_auth)`".into()],
                    counterexample: BTreeMap::new(),
                });
                continue;
            }
            for arg in &a.args {
                if let Some(k) = &arg.key
                    && k != "gate"
                {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "unknown `@verify.requires_gate` argument `{}` on `{}`",
                            k,
                            pretty_fn_name(canon)
                        ),
                        span: a.span,
                        notes: vec!["use positional `@verify.requires_gate(gate_fn)` or named `gate = gate_fn`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    continue;
                }
                let Some(raw_gate) = flatten_dotted_expr(&arg.value) else {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.requires_gate` argument on `{}` must be a function name",
                            pretty_fn_name(canon)
                        ),
                        span: arg.value.span,
                        notes: vec!["example: `@verify.requires_gate(halt_allowed)`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    continue;
                };
                match self.resolve_fn_ref(&raw_gate, pkg_id) {
                    None => {
                        diags.push(Diagnostic {
                            code: "E0763".into(),
                            message: format!(
                                "`@verify.requires_gate({})` on `{}` references unknown function `{}`",
                                raw_gate,
                                pretty_fn_name(canon),
                                raw_gate
                            ),
                            span: arg.value.span,
                            notes: vec![format!(
                                "define `{}` and annotate it with `@verify.gate`",
                                raw_gate
                            )],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    Some(resolved) => {
                        let is_gate = self.fns.get(&resolved).is_some_and(|m| m.is_gate);
                        if !is_gate {
                            diags.push(Diagnostic {
                                code: "E0763".into(),
                                message: format!(
                                    "`@verify.requires_gate({})` on `{}` references `{}`, which is not annotated with `@verify.gate`",
                                    raw_gate,
                                    pretty_fn_name(canon),
                                    pretty_fn_name(&resolved)
                                ),
                                span: arg.value.span,
                                notes: vec![format!(
                                    "add `@verify.gate` to `{}` so it is audited as an authoritative security gate",
                                    pretty_fn_name(&resolved)
                                )],
                                counterexample: BTreeMap::new(),
                            });
                        } else if !reqs.iter().any(|(g, _)| g == &resolved) {
                            reqs.push((resolved, a.span));
                        }
                    }
                }
            }
        }
        if !reqs.is_empty() {
            if self.fns.get(canon).is_some_and(|m| m.is_entrypoint) {
                for (g, gspan) in &reqs {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "entrypoint `{}` cannot defer `@verify.requires_gate({})` to external callers",
                            pretty_fn_name(canon),
                            pretty_fn_name(g)
                        ),
                        span: *gspan,
                        notes: vec![format!(
                            "call `@verify.gate` function `{}` directly inside `{}` before invoking any gated sink",
                            pretty_fn_name(g),
                            pretty_fn_name(canon)
                        )],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            self.required_gates.insert(canon.to_string(), reqs);
        }
    }

    pub(crate) fn resolve_call_target(
        &self,
        call_expr: &Expr,
        callee: &Expr,
        hir: &VerifiedHir,
        caller_pkg: u32,
    ) -> Option<String> {
        if let Some(mc) = hir.method_calls.get(&call_expr.id) {
            if let Some(sym) = &mc.resolved_sym {
                if self.fns.contains_key(sym) {
                    return Some(sym.clone());
                }
                let base_sym = sym.split("__ov__").next().unwrap_or(sym);
                if self.fns.contains_key(base_sym) {
                    return Some(base_sym.to_string());
                }
            }
            if let TypeExpr::Named { name: rty, .. } = &mc.receiver_ty {
                let rshort = strip_pkg_prefix(rty);
                if let Some(canon) = self
                    .by_type_method
                    .get(&(rty.clone(), mc.method_name.clone()))
                    .or_else(|| {
                        self.by_type_method
                            .get(&(rshort.to_string(), mc.method_name.clone()))
                    })
                {
                    return Some(canon.clone());
                }
            }
        }
        if let Some(gc) = hir.generic_calls.get(&call_expr.id)
            && self.fns.contains_key(&gc.callee_name)
        {
            return Some(gc.callee_name.clone());
        }
        let target = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };
        if let Some(dotted) = flatten_dotted_expr(target) {
            if let Some(canon) = self.resolve_fn_ref(&dotted, caller_pkg) {
                return Some(canon);
            }
        }
        None
    }

    pub(crate) fn is_linear_record(&self, name: &str) -> bool {
        self.linear_records.contains(name) || self.linear_records.contains(strip_pkg_prefix(name))
    }

    pub(crate) fn is_enum_variant_callee(&self, callee: &Expr) -> bool {
        let target = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };
        if let Some(dotted) = flatten_dotted_expr(target) {
            let short = dotted.rsplit('.').next().unwrap_or(&dotted);
            return self.enum_variants.contains(&dotted) || self.enum_variants.contains(short);
        }
        false
    }
}

// =============================================================================
// Part 2: `@verify.gate` / `@verify.requires_gate(...)` CFG Dominance (`E0763`)
// =============================================================================

#[derive(Debug, Clone)]
struct GateFlowState {
    reachable: bool,
    /// Canonical `@verify.gate` functions proven to have succeeded along EVERY path to here.
    dominated: BTreeSet<String>,
    /// Local Bool var -> gates guaranteed when var == true.
    bool_true_gates: BTreeMap<String, BTreeSet<String>>,
    /// Local Bool var -> gates guaranteed when var == false.
    bool_false_gates: BTreeMap<String, BTreeSet<String>>,
    /// Local Result/Option var -> gates guaranteed when var is Ok/Some.
    fallible_ok_gates: BTreeMap<String, BTreeSet<String>>,
}

impl GateFlowState {
    fn entry(initial_gates: BTreeSet<String>) -> Self {
        Self {
            reachable: true,
            dominated: initial_gates,
            bool_true_gates: BTreeMap::new(),
            bool_false_gates: BTreeMap::new(),
            fallible_ok_gates: BTreeMap::new(),
        }
    }

    fn unreachable() -> Self {
        Self {
            reachable: false,
            dominated: BTreeSet::new(),
            bool_true_gates: BTreeMap::new(),
            bool_false_gates: BTreeMap::new(),
            fallible_ok_gates: BTreeMap::new(),
        }
    }

    fn invalidate_var(&mut self, name: &str) {
        self.bool_true_gates.remove(name);
        self.bool_false_gates.remove(name);
        self.fallible_ok_gates.remove(name);
    }

    fn intersect_sets(a: &BTreeSet<String>, b: &BTreeSet<String>) -> BTreeSet<String> {
        a.intersection(b).cloned().collect()
    }

    fn intersect_maps(
        a: &BTreeMap<String, BTreeSet<String>>,
        b: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeMap<String, BTreeSet<String>> {
        let mut out = BTreeMap::new();
        for (k, av) in a {
            if let Some(bv) = b.get(k) {
                let inter = Self::intersect_sets(av, bv);
                if !inter.is_empty() {
                    out.insert(k.clone(), inter);
                }
            }
        }
        out
    }

    /// Sound forward must-dominate join: only gates proven on ALL reachable incoming paths survive.
    fn join(a: &Self, b: &Self) -> Self {
        match (a.reachable, b.reachable) {
            (false, false) => Self::unreachable(),
            (true, false) => a.clone(),
            (false, true) => b.clone(),
            (true, true) => Self {
                reachable: true,
                dominated: Self::intersect_sets(&a.dominated, &b.dominated),
                bool_true_gates: Self::intersect_maps(&a.bool_true_gates, &b.bool_true_gates),
                bool_false_gates: Self::intersect_maps(&a.bool_false_gates, &b.bool_false_gates),
                fallible_ok_gates: Self::intersect_maps(
                    &a.fallible_ok_gates,
                    &b.fallible_ok_gates,
                ),
            },
        }
    }
}

struct GateDominanceChecker<'a> {
    reg: &'a ProgramRegistry,
    hir: &'a VerifiedHir,
    caller_pkg: u32,
    fn_display: String,
    break_stack: Vec<Vec<GateFlowState>>,
    diags: &'a mut Vec<Diagnostic>,
    proofs: &'a mut Vec<ProofRecord>,
}

impl<'a> GateDominanceChecker<'a> {
    fn check_fn(
        reg: &'a ProgramRegistry,
        hir: &'a VerifiedHir,
        f: &FnDecl,
        canon: &str,
        diags: &'a mut Vec<Diagnostic>,
        proofs: &'a mut Vec<ProofRecord>,
    ) {
        if reg.required_gates.is_empty() {
            return;
        }
        let Some(meta) = reg.fns.get(canon) else {
            return;
        };
        if meta.is_test || meta.is_std {
            return;
        }
        let mut init_gates = BTreeSet::new();
        if !meta.is_entrypoint
            && let Some(reqs) = reg.required_gates.get(canon)
        {
            for (g, _) in reqs {
                init_gates.insert(g.clone());
            }
        }
        let mut checker = Self {
            reg,
            hir,
            caller_pkg: meta.pkg_id,
            fn_display: pretty_fn_name(canon),
            break_stack: Vec::new(),
            diags,
            proofs,
        };
        let mut state = GateFlowState::entry(init_gates);
        checker.analyze_block(&f.body, &mut state);
    }

    fn collect_mutated_vars_in_block(blk: &Block, out: &mut BTreeSet<String>) {
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, value, .. } => {
                    if let ExprKind::Ident(v) = &target.kind {
                        out.insert(v.clone());
                    }
                    Self::collect_mutated_vars_in_expr(value, out);
                }
                Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                    Self::collect_mutated_vars_in_expr(value, out);
                }
                Stmt::While { cond, body, .. } => {
                    Self::collect_mutated_vars_in_expr(cond, out);
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::For { iter, body, .. } => {
                    Self::collect_mutated_vars_in_expr(iter, out);
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::Expr { expr, .. } => Self::collect_mutated_vars_in_expr(expr, out),
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            Self::collect_mutated_vars_in_expr(t, out);
        }
    }

    fn collect_mutated_vars_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
        match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                Self::collect_mutated_vars_in_expr(cond, out);
                Self::collect_mutated_vars_in_block(then_block, out);
                if let Some(eb) = else_branch {
                    Self::collect_mutated_vars_in_expr(eb, out);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                Self::collect_mutated_vars_in_expr(scrutinee, out);
                for a in arms {
                    Self::collect_mutated_vars_in_expr(&a.body, out);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                Self::collect_mutated_vars_in_block(b, out);
            }
            _ => {}
        }
    }

    /// Returns `(gates_if_true, gates_if_false)` guaranteed by boolean condition `expr`.
    fn cond_gates(&self, expr: &Expr, state: &GateFlowState) -> (BTreeSet<String>, BTreeSet<String>) {
        match &expr.kind {
            ExprKind::Ident(v) => (
                state.bool_true_gates.get(v).cloned().unwrap_or_default(),
                state.bool_false_gates.get(v).cloned().unwrap_or_default(),
            ),
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => {
                let (t, f) = self.cond_gates(inner, state);
                (f, t)
            }
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                let (lt, lf) = self.cond_gates(left, state);
                let (rt, rf) = self.cond_gates(right, state);
                let mut t = lt;
                t.extend(rt);
                let f = GateFlowState::intersect_sets(&lf, &rf);
                (t, f)
            }
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                right,
            } => {
                let (lt, lf) = self.cond_gates(left, state);
                let (rt, rf) = self.cond_gates(right, state);
                let t = GateFlowState::intersect_sets(&lt, &rt);
                let mut f = lf;
                f.extend(rf);
                (t, f)
            }
            ExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } => match (&left.kind, &right.kind) {
                (ExprKind::Bool(true), _) => self.cond_gates(right, state),
                (_, ExprKind::Bool(true)) => self.cond_gates(left, state),
                (ExprKind::Bool(false), _) => {
                    let (t, f) = self.cond_gates(right, state);
                    (f, t)
                }
                (_, ExprKind::Bool(false)) => {
                    let (t, f) = self.cond_gates(left, state);
                    (f, t)
                }
                _ => (BTreeSet::new(), BTreeSet::new()),
            },
            ExprKind::Binary {
                op: BinOp::Ne,
                left,
                right,
            } => match (&left.kind, &right.kind) {
                (ExprKind::Bool(false), _) => self.cond_gates(right, state),
                (_, ExprKind::Bool(false)) => self.cond_gates(left, state),
                (ExprKind::Bool(true), _) => {
                    let (t, f) = self.cond_gates(right, state);
                    (f, t)
                }
                (_, ExprKind::Bool(true)) => {
                    let (t, f) = self.cond_gates(left, state);
                    (f, t)
                }
                _ => (BTreeSet::new(), BTreeSet::new()),
            },
            ExprKind::Call { callee, .. } => {
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                    && let Some(meta) = self.reg.fns.get(&canon)
                    && meta.is_gate
                    && meta.ret_kind == GateReturnKind::Bool
                {
                    let mut t = BTreeSet::new();
                    t.insert(canon);
                    return (t, BTreeSet::new());
                }
                // `r.is_ok()` / `r.is_some()` / `r.is_err()` / `r.is_none()` on a fallible gate result.
                if let ExprKind::Field { target, field } = &callee.kind {
                    let fg = self.fallible_gates(target, state);
                    if !fg.is_empty() {
                        if field == "is_ok" || field == "is_some" {
                            return (fg, BTreeSet::new());
                        }
                        if field == "is_err" || field == "is_none" {
                            return (BTreeSet::new(), fg);
                        }
                    }
                }
                (BTreeSet::new(), BTreeSet::new())
            }
            _ => (BTreeSet::new(), BTreeSet::new()),
        }
    }

    /// Returns `@verify.gate` functions proven when a fallible expression (`Result`/`Option`) is `Ok`/`Some`.
    fn fallible_gates(&self, expr: &Expr, state: &GateFlowState) -> BTreeSet<String> {
        match &expr.kind {
            ExprKind::Ident(v) => state.fallible_ok_gates.get(v).cloned().unwrap_or_default(),
            ExprKind::Call { callee, .. } => {
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                    && let Some(meta) = self.reg.fns.get(&canon)
                    && meta.is_gate
                    && meta.ret_kind == GateReturnKind::Fallible
                {
                    let mut out = BTreeSet::new();
                    out.insert(canon);
                    return out;
                }
                BTreeSet::new()
            }
            _ => BTreeSet::new(),
        }
    }

    fn analyze_block(&mut self, blk: &Block, state: &mut GateFlowState) {
        for stmt in &blk.stmts {
            if !state.reachable {
                break;
            }
            self.analyze_stmt(stmt, state);
        }
        if state.reachable
            && let Some(tail) = &blk.tail
        {
            self.analyze_expr(tail, state);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Stmt, state: &mut GateFlowState) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.analyze_expr(value, state);
                state.invalidate_var(name);
                if state.reachable {
                    let (bt, bf) = self.cond_gates(value, state);
                    if !bt.is_empty() {
                        state.bool_true_gates.insert(name.clone(), bt);
                    }
                    if !bf.is_empty() {
                        state.bool_false_gates.insert(name.clone(), bf);
                    }
                    let fg = self.fallible_gates(value, state);
                    if !fg.is_empty() {
                        state.fallible_ok_gates.insert(name.clone(), fg);
                    }
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.analyze_expr(value, state);
                for n in names {
                    state.invalidate_var(n);
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.analyze_expr(value, state);
                if let ExprKind::Ident(v) = &target.kind {
                    state.invalidate_var(v);
                    if state.reachable {
                        let (bt, bf) = self.cond_gates(value, state);
                        if !bt.is_empty() {
                            state.bool_true_gates.insert(v.clone(), bt);
                        }
                        if !bf.is_empty() {
                            state.bool_false_gates.insert(v.clone(), bf);
                        }
                        let fg = self.fallible_gates(value, state);
                        if !fg.is_empty() {
                            state.fallible_ok_gates.insert(v.clone(), fg);
                        }
                    }
                } else {
                    self.analyze_expr(target, state);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.analyze_expr(v, state);
                }
                state.reachable = false;
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.analyze_expr(v, state);
                }
                if state.reachable
                    && let Some(breaks) = self.break_stack.last_mut()
                {
                    breaks.push(state.clone());
                }
                state.reachable = false;
            }
            Stmt::Continue { .. } => {
                state.reachable = false;
            }
            Stmt::Assert { cond, .. } => {
                self.analyze_expr(cond, state);
                if state.reachable {
                    let (bt, _) = self.cond_gates(cond, state);
                    state.dominated.extend(bt);
                }
            }
            Stmt::While { cond, body, .. } => {
                let mut mutated = BTreeSet::new();
                Self::collect_mutated_vars_in_block(body, &mut mutated);
                for v in &mutated {
                    state.invalidate_var(v);
                }
                self.analyze_expr(cond, state);
                let (ct, cf) = self.cond_gates(cond, state);
                let mut body_state = state.clone();
                body_state.dominated.extend(ct);
                let mut exit_state = if matches!(&cond.kind, ExprKind::Bool(true)) {
                    GateFlowState::unreachable()
                } else {
                    let mut s = state.clone();
                    s.dominated.extend(cf);
                    s
                };
                self.break_stack.push(Vec::new());
                self.analyze_block(body, &mut body_state);
                let breaks = self.break_stack.pop().unwrap_or_default();
                for bs in breaks {
                    exit_state = GateFlowState::join(&exit_state, &bs);
                }
                for v in &mutated {
                    exit_state.invalidate_var(v);
                }
                *state = exit_state;
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                let mut mutated = BTreeSet::new();
                Self::collect_mutated_vars_in_block(body, &mut mutated);
                self.analyze_expr(iter, state);
                if let Some(st) = step {
                    self.analyze_expr(st, state);
                }
                for v in &mutated {
                    state.invalidate_var(v);
                }
                let mut body_state = state.clone();
                let mut exit_state = state.clone();
                self.break_stack.push(Vec::new());
                self.analyze_block(body, &mut body_state);
                let breaks = self.break_stack.pop().unwrap_or_default();
                for bs in breaks {
                    exit_state = GateFlowState::join(&exit_state, &bs);
                }
                for v in &mutated {
                    exit_state.invalidate_var(v);
                }
                *state = exit_state;
            }
            Stmt::Defer { body, .. } => {
                let mut defer_state = state.clone();
                self.analyze_block(body, &mut defer_state);
            }
            Stmt::Phase { body, .. } => {
                self.analyze_block(body, state);
            }
            Stmt::Ghost { .. } => {
                // Ghost blocks are 0-byte erased at runtime and NEVER satisfy runtime gate dominance!
            }
            Stmt::Expr { expr, .. } => {
                self.analyze_expr(expr, state);
            }
        }
    }

    fn pattern_is_gate_arm(pat: &Pattern) -> (bool, bool, bool) {
        // Returns `(matches_bool_true, matches_bool_false, matches_fallible_ok)`.
        match pat {
            Pattern::Bool(true, _) => (true, false, false),
            Pattern::Bool(false, _) => (false, true, false),
            Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                (false, false, short == "Ok" || short == "Some")
            }
            Pattern::Bind { pat: inner, .. } => Self::pattern_is_gate_arm(inner),
            _ => (false, false, false),
        }
    }

    fn match_arms_cover_all(arms: &[MatchArm]) -> bool {
        let mut has_wild = false;
        let mut has_true = false;
        let mut has_false = false;
        let mut has_ok = false;
        let mut has_err = false;
        let mut has_some = false;
        let mut has_none = false;
        for arm in arms {
            if arm.guard.is_some() {
                continue;
            }
            for p in &arm.patterns {
                let mut cur = p;
                while let Pattern::Bind { pat, .. } = cur {
                    cur = pat;
                }
                match cur {
                    Pattern::Wildcard(_) | Pattern::Ident(_, _) => has_wild = true,
                    Pattern::Bool(true, _) => has_true = true,
                    Pattern::Bool(false, _) => has_false = true,
                    Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                        match name.rsplit('.').next().unwrap_or(name) {
                            "Ok" => has_ok = true,
                            "Err" => has_err = true,
                            "Some" => has_some = true,
                            "None" => has_none = true,
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }
        has_wild || (has_true && has_false) || (has_ok && has_err) || (has_some && has_none)
    }

    fn analyze_expr(&mut self, expr: &Expr, state: &mut GateFlowState) {
        if !state.reachable {
            return;
        }
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, .. } = &callee.kind {
                    self.analyze_expr(target, state);
                } else {
                    self.analyze_expr(callee, state);
                }
                for a in args {
                    self.analyze_expr(&a.value, state);
                }
                if !state.reachable {
                    return;
                }
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                {
                    // Invalidate any `inout` arguments passed to the callee.
                    if let Some(meta) = self.reg.fns.get(&canon) {
                        let offset = if meta.has_self { 1 } else { 0 };
                        for (i, a) in args.iter().enumerate() {
                            if meta
                                .param_is_inout
                                .get(i + offset)
                                .copied()
                                .unwrap_or(false)
                                && let ExprKind::Ident(v) = &a.value.kind
                            {
                                state.invalidate_var(v);
                            }
                        }
                    }
                    // Check required gates on callee!
                    if let Some(reqs) = self.reg.required_gates.get(&canon) {
                        for (gate_canon, _) in reqs {
                            if state.dominated.contains(gate_canon) {
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "gated sink `{}` dominated by `@verify.gate` `{}` in `{}`",
                                        pretty_fn_name(&canon),
                                        pretty_fn_name(gate_canon),
                                        self.fn_display
                                    ),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            } else {
                                self.diags.push(Diagnostic {
                                    code: "E0763".into(),
                                    message: format!(
                                        "call to gated sink `{}` in `{}` is not dominated by `@verify.gate` function `{}` on all paths",
                                        pretty_fn_name(&canon),
                                        self.fn_display,
                                        pretty_fn_name(gate_canon)
                                    ),
                                    span: expr.span,
                                    notes: vec![format!(
                                        "guard every path reaching `{}` with a verified call to `{}` (or annotate `{}` with `@verify.requires_gate({})` if callers must enforce the gate)",
                                        pretty_fn_name(&canon),
                                        pretty_fn_name(gate_canon),
                                        self.fn_display,
                                        pretty_fn_name(gate_canon)
                                    )],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    // Non-Bool, non-Fallible `@verify.gate` call establishes the gate unconditionally.
                    if let Some(meta) = self.reg.fns.get(&canon)
                        && meta.is_gate
                        && meta.ret_kind == GateReturnKind::Always
                    {
                        state.dominated.insert(canon);
                    }
                }
            }
            ExprKind::Try(inner) => {
                self.analyze_expr(inner, state);
                if state.reachable {
                    let fg = self.fallible_gates(inner, state);
                    state.dominated.extend(fg);
                }
            }
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                self.analyze_expr(left, state);
                if !state.reachable {
                    return;
                }
                let (lt, _) = self.cond_gates(left, state);
                let mut rhs_state = state.clone();
                rhs_state.dominated.extend(lt);
                self.analyze_expr(right, &mut rhs_state);
                // Short-circuit: `right` may be skipped when `left` is false.
                *state = GateFlowState::join(state, &rhs_state);
            }
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.analyze_expr(left, state);
                if !state.reachable {
                    return;
                }
                let (_, lf) = self.cond_gates(left, state);
                let mut rhs_state = state.clone();
                rhs_state.dominated.extend(lf);
                self.analyze_expr(right, &mut rhs_state);
                // Short-circuit: `right` may be skipped when `left` is true.
                *state = GateFlowState::join(state, &rhs_state);
            }
            ExprKind::Binary { left, right, .. } => {
                self.analyze_expr(left, state);
                self.analyze_expr(right, state);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                self.analyze_expr(inner, state);
            }
            ExprKind::Index { target, index } => {
                self.analyze_expr(target, state);
                self.analyze_expr(index, state);
            }
            ExprKind::Range { start, end } => {
                self.analyze_expr(start, state);
                self.analyze_expr(end, state);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.analyze_expr(e, state);
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.analyze_expr(value, state);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.analyze_expr(fe, state);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.analyze_expr(base, state);
                for (_, fe) in fields {
                    self.analyze_expr(fe, state);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.analyze_expr(cond, state);
                if !state.reachable {
                    return;
                }
                let (ct, cf) = self.cond_gates(cond, state);
                let mut then_state = state.clone();
                then_state.dominated.extend(ct);
                self.analyze_block(then_block, &mut then_state);

                let mut else_state = state.clone();
                else_state.dominated.extend(cf);
                if let Some(eb) = else_branch {
                    self.analyze_expr(eb, &mut else_state);
                }
                *state = GateFlowState::join(&then_state, &else_state);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.analyze_expr(scrutinee, state);
                if !state.reachable {
                    return;
                }
                let (scrut_bt, scrut_bf) = self.cond_gates(scrutinee, state);
                let scrut_fg = self.fallible_gates(scrutinee, state);
                let mut merged = if Self::match_arms_cover_all(arms) {
                    GateFlowState::unreachable()
                } else {
                    state.clone()
                };
                for arm in arms {
                    let mut arm_state = state.clone();
                    let all_true = !arm.patterns.is_empty()
                        && arm.patterns.iter().all(|p| Self::pattern_is_gate_arm(p).0);
                    let all_false = !arm.patterns.is_empty()
                        && arm.patterns.iter().all(|p| Self::pattern_is_gate_arm(p).1);
                    let all_ok = !arm.patterns.is_empty()
                        && arm.patterns.iter().all(|p| Self::pattern_is_gate_arm(p).2);
                    if all_true {
                        arm_state.dominated.extend(scrut_bt.iter().cloned());
                    }
                    if all_false {
                        arm_state.dominated.extend(scrut_bf.iter().cloned());
                    }
                    if all_ok {
                        arm_state.dominated.extend(scrut_fg.iter().cloned());
                    }
                    if let Some(g) = &arm.guard {
                        self.analyze_expr(g, &mut arm_state);
                        let (gt, _) = self.cond_gates(g, &arm_state);
                        arm_state.dominated.extend(gt);
                    }
                    self.analyze_expr(&arm.body, &mut arm_state);
                    merged = GateFlowState::join(&merged, &arm_state);
                }
                *state = merged;
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.analyze_block(b, state);
            }
            ExprKind::Lambda { body, .. } => {
                // Closures may execute asynchronously or outside the caller's control flow:
                // start fail-closed with empty dominated gates.
                let mut lam_state = GateFlowState::entry(BTreeSet::new());
                self.analyze_expr(body, &mut lam_state);
            }
            _ => {}
        }
    }
}

/// Runs both `D-72` checks (`E0823` anti-mint-and-consume `@linear` theatre + `E0763`
/// `@verify.gate`/`@verify.requires_gate` CFG dominance) across all non-test functions/methods.
pub fn check_d72_linear_and_gates(program: &Program, hir: &VerifiedHir) -> D72AuditReport {
    let mut report = D72AuditReport::default();
    let reg = ProgramRegistry::build(program, &mut report.diagnostics);

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                LinearTheatreChecker::check_fn(&reg, hir, f, &f.name, &mut report.diagnostics);
                GateDominanceChecker::check_fn(
                    &reg,
                    hir,
                    f,
                    &f.name,
                    &mut report.diagnostics,
                    &mut report.proofs,
                );
            }
            Item::Impl(imp) => {
                let target_name = impl_target_name(&imp.target_ty);
                for m in &imp.methods {
                    let canon = format!("__m__{}__{}", target_name, m.name);
                    LinearTheatreChecker::check_fn(&reg, hir, m, &canon, &mut report.diagnostics);
                    GateDominanceChecker::check_fn(
                        &reg,
                        hir,
                        m,
                        &canon,
                        &mut report.diagnostics,
                        &mut report.proofs,
                    );
                }
            }
            _ => {}
        }
    }

    report
}
