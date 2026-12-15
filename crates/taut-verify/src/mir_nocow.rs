use crate::checker::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Verifies the `@mem.no_cow` (Zero Copy-on-Write) contract statically, reporting `E0704` on
/// definite aliased CoW mutations:
/// - **Pattern A**: Creating a local alias `let alias = xs` / `var alias = xs` of an RC container
///   (`List`, `Bytes`, `Text`, `Record`, etc.) and mutating either `xs` or `alias` while the other
///   is still live after the mutation (forcing an RC>=2 CoW clone).
/// - **Pattern B**: Mutating a copy derived from a non-`inout` (caller-owned/read-only) RC
///   parameter (`fn bad(xs List[Int]) { var copy = xs; copy.push(1) }`), which always forces CoW
///   because the caller retains ownership of `xs`.
pub fn verify_no_cow_contract<F, M>(
    f: &FnDecl,
    is_rc_ty: &F,
    is_mutating_method_call: &M,
    fn_inout_params: &BTreeMap<String, BTreeSet<usize>>,
) -> Vec<Diagnostic>
where
    F: Fn(&TypeExpr) -> bool,
    M: Fn(&Expr, &Expr, &str) -> bool,
{
    let mut diags = Vec::new();
    let mut rc_vars: BTreeSet<String> = BTreeSet::new();
    // Maps variable -> originating non-`inout` RC parameter name (Pattern B).
    let mut derived_from_borrowed: BTreeMap<String, String> = BTreeMap::new();
    // Bidirectional alias graph among RC variables (Pattern A).
    let aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for p in &f.params {
        if is_rc_ty(&p.ty) {
            rc_vars.insert(p.name.clone());
            if !p.is_inout {
                derived_from_borrowed.insert(p.name.clone(), p.name.clone());
            }
        }
    }

    struct NoCowState<'a, F: Fn(&TypeExpr) -> bool, M: Fn(&Expr, &Expr, &str) -> bool> {
        fn_name: &'a str,
        is_rc_ty: &'a F,
        is_mutating_method_call: &'a M,
        fn_inout_params: &'a BTreeMap<String, BTreeSet<usize>>,
        rc_vars: BTreeSet<String>,
        derived_from_borrowed: BTreeMap<String, String>,
        aliases: BTreeMap<String, BTreeSet<String>>,
        diags: &'a mut Vec<Diagnostic>,
    }

    impl<'a, F: Fn(&TypeExpr) -> bool, M: Fn(&Expr, &Expr, &str) -> bool> NoCowState<'a, F, M> {
        fn unlink_var(&mut self, v: &str) {
            if let Some(peers) = self.aliases.remove(v) {
                for peer in peers {
                    if let Some(ps) = self.aliases.get_mut(&peer) {
                        ps.remove(v);
                    }
                }
            }
        }

        fn link_alias(&mut self, dst: &str, src: &str) {
            if dst == src {
                return;
            }
            // Transitively link `dst` with `src` and all of `src`'s existing peers.
            let mut group: BTreeSet<String> = self
                .aliases
                .get(src)
                .cloned()
                .unwrap_or_default();
            group.insert(src.to_string());
            for peer in &group {
                self.aliases
                    .entry(peer.clone())
                    .or_default()
                    .insert(dst.to_string());
            }
            self.aliases
                .entry(dst.to_string())
                .or_default()
                .extend(group);
        }

        fn expr_is_rc_value(&self, e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Ident(s) => self.rc_vars.contains(s),
                ExprKind::List(_) | ExprKind::Str(_) | ExprKind::RecordUpdate { .. } => true,
                ExprKind::RecordLit { name, .. } => (self.is_rc_ty)(&TypeExpr::Named {
                    name: name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: e.span,
                }),
                ExprKind::Tuple(elems) => elems.iter().any(|el| self.expr_is_rc_value(el)),
                ExprKind::Call { callee, args } => match &callee.kind {
                    ExprKind::Ident(n) => matches!(
                        n.as_str(),
                        "push"
                            | "list_filled"
                            | "list_extend"
                            | "list_clear"
                            | "list_slice"
                            | "bytes_new"
                            | "bytes_filled"
                            | "bytes_set"
                            | "bytes_push"
                            | "bytes_append"
                            | "bytes_clear"
                            | "text_to_bytes"
                            | "str_concat"
                            | "rc_freeze_immortal"
                    ) || (n.starts_with("bytes_write_") || n.starts_with("bytes_push_"))
                        || args.first().is_some_and(|a| self.expr_is_rc_value(&a.value) && n == "push"),
                    ExprKind::Field { target, field } => {
                        let tn = match &target.kind {
                            ExprKind::Ident(s) => s.as_str(),
                            ExprKind::GenericInst { expr, .. } => match &expr.kind {
                                ExprKind::Ident(s) => s.as_str(),
                                _ => "",
                            },
                            _ => "",
                        };
                        matches!(tn, "List" | "Bytes" | "Text" | "Map" | "Set" | "OrderedMap" | "OrderedSet")
                            && matches!(field.as_str(), "new" | "filled" | "with_capacity" | "from_text" | "from_list")
                    }
                    _ => false,
                },
                ExprKind::Binary { op: BinOp::Concat, .. } => true,
                ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                    self.expr_is_rc_value(target)
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                    b.tail.as_deref().is_some_and(|t| self.expr_is_rc_value(t))
                }
                ExprKind::If { then_block, else_branch, .. } => {
                    then_block
                        .tail
                        .as_deref()
                        .is_some_and(|t| self.expr_is_rc_value(t))
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| self.expr_is_rc_value(eb))
                }
                _ => false,
            }
        }

        fn report_mutation(
            &mut self,
            root: &str,
            span: Span,
            live_after: &BTreeSet<String>,
        ) {
            if let Some(orig_param) = self.derived_from_borrowed.get(root).cloned() {
                self.diags.push(Diagnostic {
                    code: "E0704".into(),
                    message: format!(
                        "`@mem.no_cow` contract violated in `{}`: mutating `{}` (aliased from non-`inout` parameter `{}`) forces a copy-on-write clone",
                        self.fn_name, root, orig_param
                    ),
                    span,
                    notes: vec![format!(
                        "change parameter `{}` to `inout` or avoid mutating a borrowed copy inside `@mem.no_cow`",
                        orig_param
                    )],
                    counterexample: BTreeMap::new(),
                });
                return;
            }
            if let Some(peers) = self.aliases.get(root).cloned() {
                for other in peers {
                    if other != root && live_after.contains(&other) {
                        self.diags.push(Diagnostic {
                            code: "E0704".into(),
                            message: format!(
                                "`@mem.no_cow` contract violated in `{}`: mutating `{}` while alias `{}` is still live forces a copy-on-write clone",
                                self.fn_name, root, other
                            ),
                            span,
                            notes: vec![format!(
                                "eliminate live alias `{}` before mutating `{}` (use last-use move or `inout` projection)",
                                other, root
                            )],
                            counterexample: BTreeMap::new(),
                        });
                        break;
                    }
                }
            }
        }

        fn check_expr_mutations(&mut self, expr: &Expr, live_after: &BTreeSet<String>) {
            match &expr.kind {
                ExprKind::Call { callee, args } => {
                    for a in args {
                        self.check_expr_mutations(&a.value, live_after);
                    }
                    match &callee.kind {
                        ExprKind::Field { target, field } => {
                            self.check_expr_mutations(target, live_after);
                            if (self.is_mutating_method_call)(expr, target, field) {
                                if let Some(root) = no_cow_root_ident(target) {
                                    // Also check any arg of the same call reading a live alias!
                                    let mut call_live = live_after.clone();
                                    for a in args {
                                        collect_ident_reads_expr(&a.value, &mut call_live);
                                    }
                                    self.report_mutation(root, expr.span, &call_live);
                                }
                            }
                        }
                        ExprKind::GenericInst { expr: inner, .. } => {
                            if let ExprKind::Field { target, field } = &inner.kind {
                                self.check_expr_mutations(target, live_after);
                                if (self.is_mutating_method_call)(expr, target, field) {
                                    if let Some(root) = no_cow_root_ident(target) {
                                        let mut call_live = live_after.clone();
                                        for a in args {
                                            collect_ident_reads_expr(&a.value, &mut call_live);
                                        }
                                        self.report_mutation(root, expr.span, &call_live);
                                    }
                                }
                            } else {
                                self.check_expr_mutations(inner, live_after);
                            }
                        }
                        ExprKind::Ident(fname) => {
                            let is_functional_cow = matches!(
                                fname.as_str(),
                                "push"
                                    | "list_extend"
                                    | "list_clear"
                                    | "bytes_set"
                                    | "bytes_push"
                                    | "bytes_append"
                                    | "bytes_append_range"
                                    | "bytes_copy_range"
                                    | "bytes_push_text"
                                    | "bytes_clear"
                            ) || fname.starts_with("bytes_write_")
                                || fname.starts_with("bytes_push_");
                            if is_functional_cow
                                && let Some(a0) = args.first()
                                && let Some(root) = no_cow_root_ident(&a0.value)
                            {
                                let mut call_live = live_after.clone();
                                for a in args.iter().skip(1) {
                                    collect_ident_reads_expr(&a.value, &mut call_live);
                                }
                                self.report_mutation(root, expr.span, &call_live);
                            }
                            if let Some(io_idxs) = self.fn_inout_params.get(fname).cloned() {
                                for &pidx in &io_idxs {
                                    if let Some(a) = args.get(pidx)
                                        && let Some(root) = no_cow_root_ident(&a.value)
                                    {
                                        let mut call_live = live_after.clone();
                                        for (j, oa) in args.iter().enumerate() {
                                            if j != pidx {
                                                collect_ident_reads_expr(&oa.value, &mut call_live);
                                            }
                                        }
                                        self.report_mutation(root, a.value.span, &call_live);
                                    }
                                }
                            }
                        }
                        _ => {
                            self.check_expr_mutations(callee, live_after);
                        }
                    }
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                    self.check_block(b, live_after);
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    let mut cond_live = live_after.clone();
                    collect_ident_reads_block(then_block, &mut cond_live);
                    if let Some(eb) = else_branch {
                        collect_ident_reads_expr(eb, &mut cond_live);
                    }
                    self.check_expr_mutations(cond, &cond_live);
                    let saved_rc = self.rc_vars.clone();
                    let saved_bor = self.derived_from_borrowed.clone();
                    let saved_al = self.aliases.clone();
                    self.check_block(then_block, live_after);
                    self.rc_vars = saved_rc;
                    self.derived_from_borrowed = saved_bor;
                    self.aliases = saved_al;
                    if let Some(eb) = else_branch {
                        self.check_expr_mutations(eb, live_after);
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    let mut sc_live = live_after.clone();
                    for a in arms {
                        if let Some(g) = &a.guard {
                            collect_ident_reads_expr(g, &mut sc_live);
                        }
                        collect_ident_reads_expr(&a.body, &mut sc_live);
                    }
                    self.check_expr_mutations(scrutinee, &sc_live);
                    let saved_rc = self.rc_vars.clone();
                    let saved_bor = self.derived_from_borrowed.clone();
                    let saved_al = self.aliases.clone();
                    for a in arms {
                        self.rc_vars = saved_rc.clone();
                        self.derived_from_borrowed = saved_bor.clone();
                        self.aliases = saved_al.clone();
                        self.check_expr_mutations(&a.body, live_after);
                    }
                }
                ExprKind::Binary { left, right, .. }
                | ExprKind::Index {
                    target: left,
                    index: right,
                }
                | ExprKind::Range {
                    start: left,
                    end: right,
                } => {
                    let mut left_live = live_after.clone();
                    collect_ident_reads_expr(right, &mut left_live);
                    self.check_expr_mutations(left, &left_live);
                    self.check_expr_mutations(right, live_after);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Field { target: inner, .. }
                | ExprKind::TupleIndex { target: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::TryCast { expr: inner, .. }
                | ExprKind::Await(inner) => {
                    self.check_expr_mutations(inner, live_after);
                }
                ExprKind::List(es) | ExprKind::Tuple(es) => {
                    for e in es {
                        self.check_expr_mutations(e, live_after);
                    }
                }
                ExprKind::RecordLit { fields, .. } => {
                    for (_, v) in fields {
                        self.check_expr_mutations(v, live_after);
                    }
                }
                ExprKind::RecordUpdate { base, fields, .. } => {
                    self.check_expr_mutations(base, live_after);
                    for (_, v) in fields {
                        self.check_expr_mutations(v, live_after);
                    }
                }
                _ => {}
            }
        }

        fn check_block(&mut self, blk: &Block, outer_live: &BTreeSet<String>) {
            for (idx, stmt) in blk.stmts.iter().enumerate() {
                let mut live_after = outer_live.clone();
                for rem in &blk.stmts[idx + 1..] {
                    collect_ident_reads_stmt(rem, &mut live_after);
                }
                if let Some(t) = &blk.tail {
                    collect_ident_reads_expr(t, &mut live_after);
                }
                match stmt {
                    Stmt::Let { name, ty, value, .. } => {
                        self.check_expr_mutations(value, &live_after);
                        self.unlink_var(name);
                        self.derived_from_borrowed.remove(name);
                        let is_rc = ty
                            .as_ref()
                            .is_some_and(|t| (self.is_rc_ty)(t))
                            || self.expr_is_rc_value(value);
                        if is_rc {
                            self.rc_vars.insert(name.clone());
                            if let ExprKind::Ident(src) = &value.kind {
                                if self.rc_vars.contains(src) {
                                    if let Some(orig) = self.derived_from_borrowed.get(src).cloned()
                                    {
                                        self.derived_from_borrowed.insert(name.clone(), orig);
                                    }
                                    self.link_alias(name, src);
                                }
                            }
                        } else {
                            self.rc_vars.remove(name);
                        }
                    }
                    Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                        self.check_expr_mutations(value, &live_after);
                    }
                    Stmt::Assign { target, value, span, .. } => {
                        self.check_expr_mutations(value, &live_after);
                        match &target.kind {
                            ExprKind::Ident(dst) => {
                                // Rebinding `dst = expr` only aliases/replaces `dst` (not a CoW mutation of `dst`),
                                // unless `value` itself was a functional CoW call on `dst` (already checked above).
                                self.unlink_var(dst);
                                self.derived_from_borrowed.remove(dst);
                                if let ExprKind::Ident(src) = &value.kind {
                                    if self.rc_vars.contains(src) {
                                        self.rc_vars.insert(dst.clone());
                                        if let Some(orig) =
                                            self.derived_from_borrowed.get(src).cloned()
                                        {
                                            self.derived_from_borrowed.insert(dst.clone(), orig);
                                        }
                                        self.link_alias(dst, src);
                                    }
                                }
                            }
                            ExprKind::Field { .. } | ExprKind::Index { .. } => {
                                if let Some(root) = no_cow_root_ident(target) {
                                    self.report_mutation(root, *span, &live_after);
                                }
                            }
                            _ => {}
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        self.check_expr_mutations(expr, &live_after);
                    }
                    Stmt::Return { value: Some(v), .. } => {
                        self.check_expr_mutations(v, &BTreeSet::new());
                    }
                    Stmt::Break { value: Some(v), .. } => {
                        self.check_expr_mutations(v, &live_after);
                    }
                    Stmt::While { cond, body, .. } => {
                        let mut loop_live = live_after.clone();
                        collect_ident_reads_expr(cond, &mut loop_live);
                        collect_ident_reads_block(body, &mut loop_live);
                        self.check_expr_mutations(cond, &loop_live);
                        self.check_block(body, &loop_live);
                    }
                    Stmt::For { iter, body, .. } => {
                        let mut loop_live = live_after.clone();
                        collect_ident_reads_block(body, &mut loop_live);
                        self.check_expr_mutations(iter, &loop_live);
                        self.check_block(body, &loop_live);
                    }
                    Stmt::Phase { body, .. }
                    | Stmt::Defer { body, .. } => {
                        self.check_block(body, &live_after);
                    }
                    Stmt::Assert { .. }
                    | Stmt::Ghost { .. }
                    | Stmt::Return { value: None, .. }
                    | Stmt::Break { value: None, .. }
                    | Stmt::Continue { .. } => {}
                }
            }
            if let Some(t) = &blk.tail {
                self.check_expr_mutations(t, outer_live);
            }
        }
    }

    let mut st = NoCowState {
        fn_name: &f.name,
        is_rc_ty,
        is_mutating_method_call,
        fn_inout_params,
        rc_vars,
        derived_from_borrowed,
        aliases,
        diags: &mut diags,
    };
    st.check_block(&f.body, &BTreeSet::new());
    diags
}

fn no_cow_root_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
            no_cow_root_ident(target)
        }
        _ => None,
    }
}

fn collect_ident_reads_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        collect_ident_reads_stmt(s, out);
    }
    if let Some(t) = &blk.tail {
        collect_ident_reads_expr(t, out);
    }
}

fn collect_ident_reads_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Expr { expr: value, .. } => collect_ident_reads_expr(value, out),
        Stmt::Assign { target, value, .. } => {
            if !matches!(target.kind, ExprKind::Ident(_)) {
                collect_ident_reads_expr(target, out);
            }
            collect_ident_reads_expr(value, out);
        }
        Stmt::Return { value: Some(v), .. } => collect_ident_reads_expr(v, out),
        Stmt::Break { value: Some(v), .. } => collect_ident_reads_expr(v, out),
        Stmt::While { cond, body, .. } => {
            collect_ident_reads_expr(cond, out);
            collect_ident_reads_block(body, out);
        }
        Stmt::For { iter, step, body, .. } => {
            collect_ident_reads_expr(iter, out);
            if let Some(st) = step {
                collect_ident_reads_expr(st, out);
            }
            collect_ident_reads_block(body, out);
        }
        Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. } => collect_ident_reads_block(body, out),
        Stmt::Assert { .. }
        | Stmt::Ghost { .. }
        | Stmt::Return { value: None, .. }
        | Stmt::Break { value: None, .. }
        | Stmt::Continue { .. } => {}
    }
}

fn collect_ident_reads_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_ident_reads_expr(left, out);
            collect_ident_reads_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => collect_ident_reads_expr(inner, out),
        ExprKind::Call { callee, args } => {
            collect_ident_reads_expr(callee, out);
            for a in args {
                collect_ident_reads_expr(&a.value, out);
            }
        }
        ExprKind::Lambda { body, .. } => collect_ident_reads_expr(body, out),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_ident_reads_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_ident_reads_expr(base, out);
            for (_, v) in fields {
                collect_ident_reads_expr(v, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_ident_reads_expr(e, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_ident_reads_block(b, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_ident_reads_expr(cond, out);
            collect_ident_reads_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_ident_reads_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_ident_reads_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_ident_reads_expr(g, out);
                }
                collect_ident_reads_expr(&a.body, out);
            }
        }
        _ => {}
    }
}

