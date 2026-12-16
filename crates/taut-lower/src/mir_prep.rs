//! Backend-neutral Pre-MIR AST Lowering (`mir_prep.rs`).
//!
//! Lowers high-level constructs into plain synchronous Taut `FnDecl`s BEFORE
//! `taut-mir::lower_program_to_ssa_mir` runs, so MIR-only backends (`taut-llvm`,
//! `taut-kova`, etc.) never need AST expression or statement lowering:
//! 1. H10 lexical FFI scoped views (`with_bytes_slice`, `with_text_cstr`, `with_list_*_slice`)
//! 2. Auto-derived `Record.parse(...)` -> synthesized `<Record>__parse(...)` sync functions
//! 3. Stackless `async fn` -> `(ctor_fn, poll_fn)` sync functions via `async_cfg::build_async_cfg`

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

use crate::async_cfg::{AsyncCfgTerm, build_async_cfg_preempt_all_loops};
use crate::layout::{LayoutTable, RecordLayout};
use crate::{generic_ty, is_rc_type_expr, named_ty, rewrite_self_fields_to_idents};

/// Preprocess `prog` in place so every sync/async function, `Record.parse(...)`,
/// and H10 scoped FFI view lowers cleanly through `taut-mir::lower_program_to_ssa_mir`
/// with zero backend AST fallback.
///
/// NOTE: Preserves `ExprKind::Wrapping` (for `taut-mir` `in_wrapping` overflow proof flags)
/// and `__box_dyn` / `__make_closure` / `__call_closure` (already lowered by `lower_interfaces`).
pub fn preprocess_program_for_mir_llvm(prog: &mut Program, layouts: &LayoutTable) {
    let mut fn_ret_tys: BTreeMap<String, Option<TypeExpr>> = BTreeMap::new();
    for spec in crate::common::CORE_SYSCALLS {
        if spec.ret_ty != "Any" && !spec.ret_ty.is_empty() {
            fn_ret_tys.insert(
                spec.taut_name.to_string(),
                Some(parse_simple_type_str(spec.ret_ty)),
            );
        }
    }
    for item in &prog.items {
        match item {
            Item::Fn(f) if f.type_params.is_empty() => {
                fn_ret_tys.insert(f.name.clone(), f.ret_ty.clone());
            }
            Item::ExternFn(ef) => {
                fn_ret_tys.insert(ef.name.clone(), ef.ret_ty.clone());
            }
            _ => {}
        }
    }

    // 1. Expand H10 lexical FFI scopes & collect referenced `Record.parse(...)` calls.
    let mut prep = MirPrepRewriter {
        records: &layouts.records,
        needed_parsers: BTreeSet::new(),
        next_id: 0,
    };
    for item in &mut prog.items {
        if let Item::Fn(f) = item
            && f.type_params.is_empty()
        {
            prep.rewrite_block(&mut f.body);
        }
    }
    let needed_parsers = prep.needed_parsers;

    // 2. Lower `async fn` items into `(ctor_fn, poll_fn)` sync `FnDecl`s.
    let mut new_items: Vec<Item> = Vec::with_capacity(prog.items.len() + needed_parsers.len() + 8);
    let old_items = std::mem::take(&mut prog.items);
    for item in old_items {
        match item {
            Item::Fn(f) if f.is_async && f.type_params.is_empty() => {
                let (ctor_fn, poll_fn) = lower_async_fn_to_sync_fns(&f, layouts, &fn_ret_tys);
                new_items.push(Item::Fn(ctor_fn));
                new_items.push(Item::Fn(poll_fn));
            }
            other => new_items.push(other),
        }
    }

    // 3. Synthesize `<Record>__parse` sync `FnDecl`s for all referenced `Record.parse(...)` sites
    //    (matching `fn_gen_infer::emit_record_parser` exact error codes `idx + 1` and `99`).
    let existing_fns: BTreeSet<String> = new_items
        .iter()
        .filter_map(|i| match i {
            Item::Fn(f) => Some(f.name.clone()),
            _ => None,
        })
        .collect();
    for rname in needed_parsers {
        let pname = format!("{}__parse", rname);
        if existing_fns.contains(&pname) {
            continue;
        }
        if let Some(layout) = layouts.records.get(&rname)
            && !layout.fields.is_empty()
            && layout.c_layout.is_none()
        {
            new_items.push(Item::Fn(synthesize_record_parser_fn(&rname, layout)));
        }
    }

    prog.items = new_items;
}

fn parse_simple_type_str(s: &str) -> TypeExpr {
    if let Some((head, rest)) = s.split_once('[')
        && let Some(inner) = rest.strip_suffix(']')
    {
        return generic_ty(head.trim(), vec![parse_simple_type_str(inner.trim())]);
    }
    named_ty(s.trim())
}

struct MirPrepRewriter<'a> {
    records: &'a BTreeMap<String, RecordLayout>,
    needed_parsers: BTreeSet<String>,
    next_id: usize,
}

impl<'a> MirPrepRewriter<'a> {
    fn fresh_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn callee_base_name(callee: &Expr) -> Option<&str> {
        match &callee.kind {
            ExprKind::Ident(s) => Some(s.as_str()),
            ExprKind::Field { field, .. } => Some(field.as_str()),
            _ => None,
        }
    }

    fn rewrite_block(&mut self, block: &mut Block) {
        for stmt in &mut block.stmts {
            self.rewrite_stmt(stmt);
        }
        if let Some(tail) = &mut block.tail {
            self.rewrite_expr(tail);
        }
    }

    fn rewrite_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Expr { expr: value, .. } => self.rewrite_expr(value),
            Stmt::Assign { target, value, .. } => {
                self.rewrite_expr(target);
                self.rewrite_expr(value);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.rewrite_expr(v);
                }
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.rewrite_expr(v);
                }
            }
            Stmt::Assert { cond, .. } => self.rewrite_expr(cond),
            Stmt::While { cond, body, .. } => {
                self.rewrite_expr(cond);
                self.rewrite_block(body);
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                self.rewrite_expr(iter);
                if let Some(st) = step {
                    self.rewrite_expr(st);
                }
                self.rewrite_block(body);
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => self.rewrite_block(body),
            Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
        }
    }

    fn rewrite_expr(&mut self, expr: &mut Expr) {
        let span = expr.span;

        // 1. Auto-derived `Record.parse(...)` -> `<Record>__parse(...)`
        if let ExprKind::Call { callee, args } = &mut expr.kind
            && let ExprKind::Field { target, field } = &callee.kind
            && field == "parse"
            && let ExprKind::Ident(rname) = &target.kind
            && let Some(rec) = self.records.get(rname)
            && !rec.fields.is_empty()
            && rec.c_layout.is_none()
            && rec.fields.len() == args.len()
        {
            let rname_owned = rname.clone();
            for a in args.iter_mut() {
                self.rewrite_expr(&mut a.value);
            }
            self.needed_parsers.insert(rname_owned.clone());
            callee.kind = ExprKind::Ident(format!("{}__parse", rname_owned));
            return;
        }

        // 2. H10 lexical FFI scoped views (`with_bytes_slice`, `with_text_cstr`, `with_list_*_slice`)
        if let ExprKind::Call { callee, args } = &mut expr.kind
            && args.len() == 2
        {
            let ptr_helper = match Self::callee_base_name(callee) {
                Some("with_bytes_slice") => Some("__mir_bytes_data_ptr"),
                Some("with_text_cstr") => Some("__mir_text_cstr_ptr"),
                Some(n) if n.starts_with("with_list_") && n.ends_with("_slice") => {
                    Some("__mir_list_data_ptr")
                }
                _ => None,
            };
            if let Some(ptr_helper) = ptr_helper
                && matches!(args[1].value.kind, ExprKind::Lambda { .. })
            {
                let mut target_arg = args[0].value.clone();
                self.rewrite_expr(&mut target_arg);
                let lambda_arg = args[1].value.clone();
                if let ExprKind::Lambda { params, body, .. } = lambda_arg.kind {
                    let cid = self.fresh_id();
                    let tmp_var = format!("__mir_scope_obj_{}", cid);
                    let ptr_param = params
                        .first()
                        .map(|p| p.name.clone())
                        .unwrap_or_else(|| format!("__mir_p_{}", cid));
                    let len_param = params
                        .get(1)
                        .map(|p| p.name.clone())
                        .unwrap_or_else(|| format!("__mir_n_{}", cid));
                    let mut body_expr = *body;
                    self.rewrite_expr(&mut body_expr);
                    let stmts = vec![
                        Stmt::Let {
                            name: tmp_var.clone(),
                            ty: None,
                            value: target_arg,
                            is_mut: false,
                            span,
                        },
                        Stmt::Let {
                            name: ptr_param,
                            ty: Some(generic_ty("Ptr", vec![named_ty("UInt8")])),
                            value: mk_call(ptr_helper, vec![mk_ident(&tmp_var, span)], span),
                            is_mut: false,
                            span,
                        },
                        Stmt::Let {
                            name: len_param,
                            ty: Some(named_ty("Int")),
                            value: mk_call("len", vec![mk_ident(&tmp_var, span)], span),
                            is_mut: false,
                            span,
                        },
                    ];
                    expr.kind = ExprKind::Block(Block {
                        stmts,
                        tail: Some(Box::new(body_expr)),
                        span,
                    });
                    return;
                }
            }
        }

        // 3. Recurse into children
        match &mut expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range {
                start: left,
                end: right,
            } => {
                self.rewrite_expr(left);
                self.rewrite_expr(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::MatchPred { scrutinee: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::ArrayRepeat { value: inner, .. } => self.rewrite_expr(inner),
            ExprKind::Call { callee, args } => {
                self.rewrite_expr(callee);
                for a in args {
                    self.rewrite_expr(&mut a.value);
                }
            }
            ExprKind::Index { target, index } => {
                self.rewrite_expr(target);
                self.rewrite_expr(index);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.rewrite_expr(fe);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.rewrite_expr(base);
                for (_, fe) in fields {
                    self.rewrite_expr(fe);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
                for e in es {
                    self.rewrite_expr(e);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            }
            | ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr(cond);
                self.rewrite_block(then_block);
                if let Some(eb) = else_branch {
                    self.rewrite_expr(eb);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.rewrite_expr(g);
                    }
                    self.rewrite_expr(&mut arm.body);
                }
            }
            ExprKind::Block(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b) => self.rewrite_block(b),
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.rewrite_expr(iter);
                self.rewrite_block(body);
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.rewrite_expr(lo);
                self.rewrite_expr(hi);
                self.rewrite_expr(body);
            }
            ExprKind::Lambda { body, .. } => self.rewrite_expr(body),
        }
    }
}

fn mk_ident(name: &str, span: Span) -> Expr {
    Expr::new(ExprKind::Ident(name.to_string()), span)
}

fn mk_int(val: i64, span: Span) -> Expr {
    Expr::new(ExprKind::Int(val), span)
}

fn mk_str(val: &str, span: Span) -> Expr {
    Expr::new(ExprKind::Str(val.to_string()), span)
}

fn mk_expr_stmt(expr: Expr, span: Span) -> Stmt {
    Stmt::Expr {
        expr,
        is_discard: false,
        span,
    }
}

fn mk_call(callee: &str, args: Vec<Expr>, span: Span) -> Expr {
    Expr::new(
        ExprKind::Call {
            callee: Box::new(mk_ident(callee, span)),
            args: args
                .into_iter()
                .map(|value| CallArg { name: None, value })
                .collect(),
        },
        span,
    )
}

fn subst_ident(expr: &Expr, from: &str, to: &str) -> Expr {
    let mut e = expr.clone();
    match &mut e.kind {
        ExprKind::Ident(s) if s == from => *s = to.to_string(),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            *left = Box::new(subst_ident(left, from, to));
            *right = Box::new(subst_ident(right, from, to));
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner) => {
            *inner = Box::new(subst_ident(inner, from, to));
        }
        ExprKind::Index { target, index } => {
            *target = Box::new(subst_ident(target, from, to));
            *index = Box::new(subst_ident(index, from, to));
        }
        ExprKind::Call { callee, args } => {
            *callee = Box::new(subst_ident(callee, from, to));
            for a in args {
                a.value = subst_ident(&a.value, from, to);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            *cond = Box::new(subst_ident(cond, from, to));
            if let Some(t) = &mut then_block.tail {
                *t = Box::new(subst_ident(t, from, to));
            }
            if let Some(eb) = else_branch {
                *eb = Box::new(subst_ident(eb, from, to));
            }
        }
        _ => {}
    }
    e
}

fn synthesize_record_parser_fn(rname: &str, layout: &RecordLayout) -> FnDecl {
    let span = Span::default();
    let mut stmts: Vec<Stmt> = Vec::new();
    for (idx, fl) in layout.fields.iter().enumerate() {
        for pred in &fl.preds {
            let cond = subst_ident(pred, "self", &fl.name);
            let neg = Expr::new(
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond),
                },
                span,
            );
            let ret_err = Stmt::Return {
                value: Some(mk_call("Err", vec![mk_int((idx + 1) as i64, span)], span)),
                span,
            };
            stmts.push(mk_expr_stmt(
                Expr::new(
                    ExprKind::If {
                        cond: Box::new(neg),
                        then_block: Block {
                            stmts: vec![ret_err],
                            tail: None,
                            span,
                        },
                        else_branch: None,
                    },
                    span,
                ),
                span,
            ));
        }
    }
    let rec_field_names: BTreeSet<String> = layout.fields.iter().map(|f| f.name.clone()).collect();
    for wc in &layout.where_clauses {
        let cond = rewrite_self_fields_to_idents(wc, &rec_field_names);
        let neg = Expr::new(
            ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(cond),
            },
            span,
        );
        let ret_err = Stmt::Return {
            value: Some(mk_call("Err", vec![mk_int(99, span)], span)),
            span,
        };
        stmts.push(mk_expr_stmt(
            Expr::new(
                ExprKind::If {
                    cond: Box::new(neg),
                    then_block: Block {
                        stmts: vec![ret_err],
                        tail: None,
                        span,
                    },
                    else_branch: None,
                },
                span,
            ),
            span,
        ));
    }
    let rec_lit = Expr::new(
        ExprKind::RecordLit {
            name: rname.to_string(),
            version: None,
            fields: layout
                .fields
                .iter()
                .map(|fl| (fl.name.clone(), mk_ident(&fl.name, span)))
                .collect(),
        },
        span,
    );
    let tail = mk_call("Ok", vec![rec_lit], span);
    FnDecl {
        attrs: Vec::new(),
        is_pub: false,
        is_pub_pkg: false,
        is_pure: false,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: format!("{}__parse", rname),
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params: layout
            .fields
            .iter()
            .map(|fl| ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: fl.name.clone(),
                ty: fl.ty.clone(),
                predicate: None,
                default: None,
                span,
            })
            .collect(),
        ret_ty: Some(generic_ty("Result", vec![named_ty(rname), named_ty("Int")])),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts,
            tail: Some(Box::new(tail)),
            span,
        },
        span,
    }
}

/// Lowers `async fn f(params...) -> R` into two synchronous `FnDecl`s:
/// 1. `fn f(params...) -> Int` (tagged `@__taut_async_ctor`): allocates the Perceus async frame,
///    stores params into frame slots, and returns the frame handle.
/// 2. `fn f__poll(__frame Int) -> Int` (tagged `@__taut_async_poll` + `@__taut_async_frame_vars`):
///    executes the stackless state machine over `AsyncCfg` blocks with exact RC frame-slot
///    synchronization and M:N cooperative preemption backedges.
fn lower_async_fn_to_sync_fns(
    f: &FnDecl,
    layouts: &LayoutTable,
    fn_ret_tys: &BTreeMap<String, Option<TypeExpr>>,
) -> (FnDecl, FnDecl) {
    let span = f.span;
    let cfg = build_async_cfg_preempt_all_loops(
        f,
        &layouts.alias_bases,
        &layouts.record_names,
        &layouts.enum_names,
        &layouts.enum_tags,
        fn_ret_tys,
    );
    let fn_returns_rc = f.ret_ty.as_ref().is_some_and(|t| {
        is_rc_type_expr(
            t,
            &layouts.alias_bases,
            &layouts.record_names,
            &layouts.enum_names,
        )
    });
    let poll_name = format!("{}__poll", f.name);

    // 1. Constructor function `f(params...) -> Future[R]`
    let fut_ret_ty = generic_ty(
        "Future",
        vec![f.ret_ty.clone().unwrap_or_else(|| named_ty("Unit"))],
    );
    let mut ctor_stmts: Vec<Stmt> = Vec::new();
    let mut alloc_args = vec![
        mk_int(cfg.total_slots, span),
        mk_str(&poll_name, span),
        mk_int(cfg.rc_mask as i64, span),
    ];
    for &w in &cfg.rc_mask_words {
        alloc_args.push(mk_int(w as i64, span));
    }
    ctor_stmts.push(Stmt::Let {
        name: "__fr".to_string(),
        ty: Some(fut_ret_ty.clone()),
        value: mk_call("__taut_async_alloc", alloc_args, span),
        is_mut: false,
        span,
    });
    for p in &f.params {
        let slot = cfg.frame_slots[&p.name];
        let helper = if cfg.rc_vars.contains(&p.name) {
            "__taut_async_slot_set_owned"
        } else {
            "__taut_async_slot_set"
        };
        ctor_stmts.push(mk_expr_stmt(
            mk_call(
                helper,
                vec![
                    mk_ident("__fr", span),
                    mk_int(slot, span),
                    mk_ident(&p.name, span),
                ],
                span,
            ),
            span,
        ));
    }
    let mut ctor_attrs = f.attrs.clone();
    ctor_attrs.push(Attr {
        name: "__taut_async_ctor".to_string(),
        source_name: None,
        args: Vec::new(),
        span,
    });
    let ctor_fn = FnDecl {
        attrs: ctor_attrs,
        is_pub: f.is_pub,
        is_pub_pkg: f.is_pub_pkg,
        is_pure: false,
        is_async: false,
        is_test: f.is_test,
        is_unsafe: f.is_unsafe,
        is_comptime: false,
        is_ghost: false,
        name: f.name.clone(),
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params: f.params.clone(),
        ret_ty: Some(fut_ret_ty),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts: ctor_stmts,
            tail: Some(Box::new(mk_ident("__fr", span))),
            span,
        },
        span,
    };

    // 2. Poll state-machine function `f__poll(__frame Int) -> Int`
    let mut poll_stmts: Vec<Stmt> = Vec::new();
    for (vname, &slot) in &cfg.frame_slots {
        let vty = cfg
            .var_types
            .get(vname)
            .cloned()
            .unwrap_or_else(|| named_ty("Int"));
        poll_stmts.push(Stmt::Let {
            name: vname.clone(),
            ty: Some(vty),
            value: mk_call(
                "__taut_async_slot_get",
                vec![mk_ident("__frame", span), mk_int(slot, span)],
                span,
            ),
            is_mut: true,
            span,
        });
    }

    // Assign state IDs:
    // - state 0 -> bb case 0
    // - await poll states -> 1..=K (mapped to distinct bb cases `blocks.len() + k`)
    // - preempt resume states -> K+1.. (mapped directly to target block index)
    let base_poll_case = cfg.blocks.len() as i64;
    let mut poll_states: BTreeMap<usize, (i64, i64)> = BTreeMap::new();
    let mut next_state_id = 1i64;
    for (bi, blk) in cfg.blocks.iter().enumerate() {
        if matches!(blk.term, AsyncCfgTerm::Await { .. }) {
            let pstate = next_state_id;
            next_state_id += 1;
            let pcase = base_poll_case + (poll_states.len() as i64);
            poll_states.insert(bi, (pstate, pcase));
        }
    }
    let mut preempt_states: BTreeMap<usize, (i64, i64)> = BTreeMap::new();
    for (bi, blk) in cfg.blocks.iter().enumerate() {
        if let AsyncCfgTerm::PreemptBackEdge(target) = blk.term {
            let rstate = next_state_id;
            next_state_id += 1;
            preempt_states.insert(bi, (rstate, target as i64));
        }
    }

    let emit_save_all_slots = |dst: &mut Vec<Stmt>| {
        for (vname, &slot) in &cfg.frame_slots {
            dst.push(mk_expr_stmt(
                mk_call(
                    "__taut_async_slot_set",
                    vec![
                        mk_ident("__frame", span),
                        mk_int(slot, span),
                        mk_ident(vname, span),
                    ],
                    span,
                ),
                span,
            ));
        }
    };

    // Map saved `__frame[0]` state to initial `__bb` dispatch case (`-1` => already done -> return 1).
    let mut init_arms: Vec<MatchArm> = Vec::new();
    init_arms.push(MatchArm {
        patterns: vec![Pattern::Int(0, span)],
        guard: None,
        body: mk_int(0, span),
        span,
    });
    for &(pstate, pcase) in poll_states.values() {
        init_arms.push(MatchArm {
            patterns: vec![Pattern::Int(pstate, span)],
            guard: None,
            body: mk_int(pcase, span),
            span,
        });
    }
    for &(rstate, rtarget) in preempt_states.values() {
        init_arms.push(MatchArm {
            patterns: vec![Pattern::Int(rstate, span)],
            guard: None,
            body: mk_int(rtarget, span),
            span,
        });
    }
    init_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(span)],
        guard: None,
        body: mk_int(-1, span),
        span,
    });
    poll_stmts.push(Stmt::Let {
        name: "__bb".to_string(),
        ty: Some(named_ty("Int")),
        value: Expr::new(
            ExprKind::Match {
                scrutinee: Box::new(mk_call(
                    "__taut_async_slot_get",
                    vec![mk_ident("__frame", span), mk_int(0, span)],
                    span,
                )),
                arms: init_arms,
            },
            span,
        ),
        is_mut: true,
        span,
    });

    // Build `match __bb` arms for every AsyncCfgBlock + every poll resume case.
    let mut dispatch_arms: Vec<MatchArm> = Vec::new();
    for (bi, blk) in cfg.blocks.iter().enumerate() {
        let mut arm_stmts = blk.stmts.clone();
        match &blk.term {
            AsyncCfgTerm::Goto(target) => {
                arm_stmts.push(Stmt::Assign {
                    id: NodeId::DUMMY,
                    target: mk_ident("__bb", span),
                    op: AssignOp::Set,
                    value: mk_int(*target as i64, span),
                    span,
                });
            }
            AsyncCfgTerm::PreemptBackEdge(target) => {
                let (rstate, _) = preempt_states[&bi];
                let mut yield_stmts = Vec::new();
                emit_save_all_slots(&mut yield_stmts);
                yield_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![mk_ident("__frame", span), mk_int(3, span), mk_int(0, span)],
                        span,
                    ),
                    span,
                ));
                yield_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![
                            mk_ident("__frame", span),
                            mk_int(0, span),
                            mk_int(rstate, span),
                        ],
                        span,
                    ),
                    span,
                ));
                yield_stmts.push(Stmt::Return {
                    value: Some(mk_int(0, span)),
                    span,
                });
                arm_stmts.push(mk_expr_stmt(
                    Expr::new(
                        ExprKind::If {
                            cond: Box::new(mk_call("__taut_async_preempt_check", Vec::new(), span)),
                            then_block: Block {
                                stmts: yield_stmts,
                                tail: None,
                                span,
                            },
                            else_branch: Some(Box::new(Expr::new(
                                ExprKind::Block(Block {
                                    stmts: vec![Stmt::Assign {
                                        id: NodeId::DUMMY,
                                        target: mk_ident("__bb", span),
                                        op: AssignOp::Set,
                                        value: mk_int(*target as i64, span),
                                        span,
                                    }],
                                    tail: None,
                                    span,
                                }),
                                span,
                            ))),
                        },
                        span,
                    ),
                    span,
                ));
            }
            AsyncCfgTerm::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                arm_stmts.push(mk_expr_stmt(
                    Expr::new(
                        ExprKind::If {
                            cond: Box::new(cond.clone()),
                            then_block: Block {
                                stmts: vec![Stmt::Assign {
                                    id: NodeId::DUMMY,
                                    target: mk_ident("__bb", span),
                                    op: AssignOp::Set,
                                    value: mk_int(*then_bb as i64, span),
                                    span,
                                }],
                                tail: None,
                                span,
                            },
                            else_branch: Some(Box::new(Expr::new(
                                ExprKind::Block(Block {
                                    stmts: vec![Stmt::Assign {
                                        id: NodeId::DUMMY,
                                        target: mk_ident("__bb", span),
                                        op: AssignOp::Set,
                                        value: mk_int(*else_bb as i64, span),
                                        span,
                                    }],
                                    tail: None,
                                    span,
                                }),
                                span,
                            ))),
                        },
                        span,
                    ),
                    span,
                ));
            }
            AsyncCfgTerm::Await {
                child_expr,
                bind_var,
                next_bb,
            } => {
                let (pstate, pcase) = poll_states[&bi];
                emit_save_all_slots(&mut arm_stmts);
                arm_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set_owned",
                        vec![
                            mk_ident("__frame", span),
                            mk_int(3, span),
                            child_expr.clone(),
                        ],
                        span,
                    ),
                    span,
                ));
                arm_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![
                            mk_ident("__frame", span),
                            mk_int(0, span),
                            mk_int(pstate, span),
                        ],
                        span,
                    ),
                    span,
                ));
                arm_stmts.push(Stmt::Assign {
                    id: NodeId::DUMMY,
                    target: mk_ident("__bb", span),
                    op: AssignOp::Set,
                    value: mk_int(pcase, span),
                    span,
                });

                // Poll resume arm (`pcase`)
                let mut poll_arm_stmts: Vec<Stmt> = Vec::new();
                poll_arm_stmts.push(Stmt::Let {
                    name: "__cf".to_string(),
                    ty: Some(named_ty("Int")),
                    value: mk_call(
                        "__taut_async_slot_get",
                        vec![mk_ident("__frame", span), mk_int(3, span)],
                        span,
                    ),
                    is_mut: false,
                    span,
                });
                poll_arm_stmts.push(mk_expr_stmt(
                    Expr::new(
                        ExprKind::If {
                            cond: Box::new(Expr::new(
                                ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(mk_call(
                                        "__taut_async_poll_frame",
                                        vec![mk_ident("__cf", span)],
                                        span,
                                    )),
                                    right: Box::new(mk_int(0, span)),
                                },
                                span,
                            )),
                            then_block: Block {
                                stmts: vec![Stmt::Return {
                                    value: Some(mk_int(0, span)),
                                    span,
                                }],
                                tail: None,
                                span,
                            },
                            else_branch: None,
                        },
                        span,
                    ),
                    span,
                ));
                poll_arm_stmts.push(Stmt::Let {
                    name: "__cres".to_string(),
                    ty: Some(named_ty("Int")),
                    value: mk_call(
                        "__taut_async_slot_get",
                        vec![mk_ident("__cf", span), mk_int(2, span)],
                        span,
                    ),
                    is_mut: false,
                    span,
                });
                poll_arm_stmts.push(mk_expr_stmt(
                    mk_call("__taut_async_rc_dec", vec![mk_ident("__cf", span)], span),
                    span,
                ));
                poll_arm_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![mk_ident("__frame", span), mk_int(3, span), mk_int(0, span)],
                        span,
                    ),
                    span,
                ));
                if let Some(bname) = bind_var {
                    let slot = cfg.frame_slots[bname];
                    let val_expr = if cfg.rc_vars.contains(bname) {
                        mk_call("__taut_async_take_owned", vec![mk_ident("__cres", span)], span)
                    } else {
                        mk_ident("__cres", span)
                    };
                    poll_arm_stmts.push(Stmt::Assign {
                        id: NodeId::DUMMY,
                        target: mk_ident(bname, span),
                        op: AssignOp::Set,
                        value: val_expr,
                        span,
                    });
                    poll_arm_stmts.push(mk_expr_stmt(
                        mk_call(
                            "__taut_async_slot_set",
                            vec![
                                mk_ident("__frame", span),
                                mk_int(slot, span),
                                mk_ident(bname, span),
                            ],
                            span,
                        ),
                        span,
                    ));
                }
                poll_arm_stmts.push(Stmt::Assign {
                    id: NodeId::DUMMY,
                    target: mk_ident("__bb", span),
                    op: AssignOp::Set,
                    value: mk_int(*next_bb as i64, span),
                    span,
                });
                dispatch_arms.push(MatchArm {
                    patterns: vec![Pattern::Int(pcase, span)],
                    guard: None,
                    body: Expr::new(
                        ExprKind::Block(Block {
                            stmts: poll_arm_stmts,
                            tail: None,
                            span,
                        }),
                        span,
                    ),
                    span,
                });
            }
            AsyncCfgTerm::Return(val_opt) => {
                let res_expr = val_opt.clone().unwrap_or_else(|| mk_int(0, span));
                let res_helper = if fn_returns_rc {
                    "__taut_async_slot_set_owned"
                } else {
                    "__taut_async_slot_set"
                };
                // Evaluate return value BEFORE saving frame slots? Wait: saving frame slots only reads
                // them (never mutates), and if res_expr modifies a local or calls a fn, evaluating res_expr
                // FIRST matches `emit_async_fn`!
                let ret_tmp = "__async_ret_val";
                arm_stmts.push(Stmt::Let {
                    name: ret_tmp.to_string(),
                    ty: f.ret_ty.clone().or_else(|| Some(named_ty("Int"))),
                    value: res_expr,
                    is_mut: false,
                    span,
                });
                emit_save_all_slots(&mut arm_stmts);
                arm_stmts.push(mk_expr_stmt(
                    mk_call(
                        res_helper,
                        vec![
                            mk_ident("__frame", span),
                            mk_int(2, span),
                            mk_ident(ret_tmp, span),
                        ],
                        span,
                    ),
                    span,
                ));
                arm_stmts.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![
                            mk_ident("__frame", span),
                            mk_int(0, span),
                            mk_int(-1, span),
                        ],
                        span,
                    ),
                    span,
                ));
                arm_stmts.push(Stmt::Return {
                    value: Some(mk_int(1, span)),
                    span,
                });
            }
        }
        dispatch_arms.push(MatchArm {
            patterns: vec![Pattern::Int(bi as i64, span)],
            guard: None,
            body: Expr::new(
                ExprKind::Block(Block {
                    stmts: arm_stmts,
                    tail: None,
                    span,
                }),
                span,
            ),
            span,
        });
    }
    dispatch_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(span)],
        guard: None,
        body: Expr::new(
            ExprKind::Block(Block {
                stmts: vec![Stmt::Return {
                    value: Some(mk_int(1, span)),
                    span,
                }],
                tail: None,
                span,
            }),
            span,
        ),
        span,
    });

    poll_stmts.push(Stmt::While {
        label: None,
        cond: Expr::new(
            ExprKind::Binary {
                op: BinOp::Ge,
                left: Box::new(mk_ident("__bb", span)),
                right: Box::new(mk_int(0, span)),
            },
            span,
        ),
        invariants: Vec::new(),
        decreases: None,
        body: Block {
            stmts: vec![mk_expr_stmt(
                Expr::new(
                    ExprKind::Match {
                        scrutinee: Box::new(mk_ident("__bb", span)),
                        arms: dispatch_arms,
                    },
                    span,
                ),
                span,
            )],
            tail: None,
            span,
        },
        span,
    });

    let frame_var_args: Vec<AttrArg> = cfg
        .frame_slots
        .keys()
        .map(|k| AttrArg {
            key: None,
            value: mk_str(k, span),
        })
        .collect();
    let poll_fn = FnDecl {
        attrs: vec![
            Attr {
                name: "__taut_async_poll".to_string(),
                source_name: None,
                args: Vec::new(),
                span,
            },
            Attr {
                name: "__taut_async_frame_vars".to_string(),
                source_name: None,
                args: frame_var_args,
                span,
            },
        ],
        is_pub: false,
        is_pub_pkg: false,
        is_pure: false,
        is_async: false,
        is_test: false,
        is_unsafe: f.is_unsafe,
        is_comptime: false,
        is_ghost: false,
        name: poll_name,
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params: vec![ParamDecl {
            is_inout: false,
            is_comptime: false,
            is_variadic: false,
            name: "__frame".to_string(),
            ty: named_ty("Int"),
            predicate: None,
            default: None,
            span,
        }],
        ret_ty: Some(named_ty("Int")),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts: poll_stmts,
            tail: Some(Box::new(mk_int(1, span))),
            span,
        },
        span,
    };

    (ctor_fn, poll_fn)
}
