//! Backend-neutral Pre-MIR AST Lowering (`mir_prep.rs`).
//!
//! Lowers high-level constructs into plain synchronous Taut `FnDecl`s BEFORE
//! `taut-mir::lower_program_to_ssa_mir` runs, so MIR-only backends (`taut-llvm`,
//! `taut-kova`, etc.) never need AST expression or statement lowering:
//! 1. H10 lexical FFI scoped views (`with_bytes_slice`, `with_text_cstr`, `with_list_*_slice`)
//! 2. Auto-derived `Record.parse(...)` -> synthesized `<Record>__parse(...)` sync functions
//! 3. Stackless `async fn` -> `(ctor_fn, poll_fn)` sync functions via `async_cfg::build_async_cfg`

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast_visit::{AstMutVisitor, walk_expr_mut, walk_stmt_mut};
use taut_syntax::*;

use crate::async_cfg::{AsyncCfgTerm, build_async_cfg_preempt_all_loops};
use crate::layout::{LayoutTable, RecordLayout};
use crate::{generic_ty, is_rc_type_expr, named_ty, rewrite_self_fields_to_idents};

pub(crate) fn is_std_ffi_source_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| p.ends_with("std/ffi/ffi.taut") || p.ends_with("std\\ffi\\ffi.taut"))
}

pub(crate) fn collect_user_non_std_ffi_fns(prog: &Program) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for item in &prog.items {
        if let Item::Fn(f) = item
            && !is_std_ffi_source_file(prog, f.span.file_id)
        {
            out.insert(f.name.clone());
        }
    }
    out
}

pub(crate) fn callee_base_name(callee: &Expr) -> Option<&str> {
    match &callee.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}

/// Shared H10 lexical FFI scoped-view expansion (`with_bytes_slice`, `with_text_cstr`,
/// `with_list_*_slice`) used by both `mir_prep` (`prefix = "__mir"`) and `kova_prep`
/// (`prefix = "__kova"`), preserving the `DEF-175` `user_non_std_ffi_fns` guard.
pub(crate) fn try_rewrite_scoped_ffi_view<F>(
    expr: &mut Expr,
    user_non_std_ffi_fns: &BTreeSet<String>,
    prefix: &str,
    typed_bindings: bool,
    fresh_id: &mut usize,
    mut rewrite_subexpr: F,
) -> bool
where
    F: FnMut(&mut Expr),
{
    let span = expr.span;
    let ExprKind::Call { callee, args } = &mut expr.kind else {
        return false;
    };
    if args.len() != 2
        || matches!(&callee.kind, ExprKind::Ident(s) if user_non_std_ffi_fns.contains(s))
        || !matches!(args[1].value.kind, ExprKind::Lambda { .. })
    {
        return false;
    }
    let helper_suffix = match callee_base_name(callee) {
        Some("with_bytes_slice") => "bytes_data_ptr",
        Some("with_text_cstr") => "text_cstr_ptr",
        Some(n) if n.starts_with("with_list_") && n.ends_with("_slice") => "list_data_ptr",
        _ => return false,
    };
    let ptr_helper = format!("{prefix}_{helper_suffix}");
    let mut target_arg = args[0].value.clone();
    rewrite_subexpr(&mut target_arg);
    let lambda_arg = args[1].value.clone();
    let ExprKind::Lambda { params, body, .. } = lambda_arg.kind else {
        return false;
    };
    let cid = *fresh_id;
    *fresh_id += 1;
    let tmp_var = format!("{prefix}_scope_obj_{cid}");
    let ptr_param = params
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| format!("{prefix}_p_{cid}"));
    let len_param = params
        .get(1)
        .map(|p| p.name.clone())
        .unwrap_or_else(|| format!("{prefix}_n_{cid}"));
    let mut body_expr = *body;
    rewrite_subexpr(&mut body_expr);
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
            ty: typed_bindings.then(|| generic_ty("Ptr", vec![named_ty("UInt8")])),
            value: mk_call(&ptr_helper, vec![mk_ident(&tmp_var, span)], span),
            is_mut: false,
            span,
        },
        Stmt::Let {
            name: len_param,
            ty: typed_bindings.then(|| named_ty("Int")),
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
    true
}

/// Shared `Record.parse(...)` parser function synthesizer used by both `mir_prep` and `kova_prep`
/// (error codes `idx + 1` for field predicates and `99` for record `where` clauses).
pub(crate) fn synthesize_record_parser_fn_decl(
    fn_name: String,
    rname: &str,
    fields: &[(String, TypeExpr, Vec<Expr>)],
    where_clauses: &[Expr],
    span: Span,
) -> FnDecl {
    let mut stmts: Vec<Stmt> = Vec::new();
    let push_check = |stmts: &mut Vec<Stmt>, cond: Expr, err_code: i64| {
        let neg = Expr::new(
            ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(cond),
            },
            span,
        );
        let ret_err = Stmt::Return {
            value: Some(mk_call("Err", vec![mk_int(err_code, span)], span)),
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
    };
    for (idx, (fname, _, preds)) in fields.iter().enumerate() {
        for pred in preds {
            let cond = taut_syntax::subst_ident_in_expr(pred, "self", fname);
            push_check(&mut stmts, cond, (idx + 1) as i64);
        }
    }
    let rec_field_names: BTreeSet<String> = fields.iter().map(|(n, _, _)| n.clone()).collect();
    for wc in where_clauses {
        let cond = rewrite_self_fields_to_idents(wc, &rec_field_names);
        push_check(&mut stmts, cond, 99);
    }
    let rec_lit = Expr::new(
        ExprKind::RecordLit {
            name: rname.to_string(),
            version: None,
            fields: fields
                .iter()
                .map(|(fname, _, _)| (fname.clone(), mk_ident(fname, span)))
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
        name: fn_name,
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params: fields
            .iter()
            .map(|(fname, fty, _)| ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: fname.clone(),
                ty: fty.clone(),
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

/// Preprocess `prog` in place so every sync/async function, `Record.parse(...)`,
/// and H10 scoped FFI view lowers cleanly through `taut-mir::lower_program_to_ssa_mir`
/// with zero backend AST fallback.
///
/// NOTE: Preserves `ExprKind::Wrapping` (for `taut-mir` `in_wrapping` overflow proof flags)
/// and `__box_dyn` / `__make_closure` / `__call_closure` (already lowered by `lower_interfaces`).
pub fn preprocess_program_for_mir_llvm(
    prog: &mut Program,
    layouts: &LayoutTable,
    hir: Option<&VerifiedHir>,
) {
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

    // 1. Expand H10 lexical FFI scopes (guarded by DEF-175 `user_non_std_ffi_fns`)
    //    & collect referenced `Record.parse(...)` calls.
    let user_non_std_ffi_fns = collect_user_non_std_ffi_fns(prog);
    let mut prep = MirPrepRewriter {
        records: &layouts.records,
        user_non_std_ffi_fns: &user_non_std_ffi_fns,
        needed_parsers: BTreeSet::new(),
        next_id: 0,
    };
    for item in &mut prog.items {
        if let Item::Fn(f) = item
            && f.type_params.is_empty()
        {
            prep.visit_block_mut(&mut f.body);
        }
    }
    let needed_parsers = prep.needed_parsers;

    // 2. Lower `async fn` items into `(ctor_fn, poll_fn)` sync `FnDecl`s.
    let mut new_items: Vec<Item> = Vec::with_capacity(prog.items.len() + needed_parsers.len() + 8);
    let old_items = std::mem::take(&mut prog.items);
    for item in old_items {
        match item {
            Item::Fn(f) if f.is_async && f.type_params.is_empty() => {
                let (ctor_fn, poll_fn) = lower_async_fn_to_sync_fns(&f, layouts, &fn_ret_tys, hir);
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
    user_non_std_ffi_fns: &'a BTreeSet<String>,
    needed_parsers: BTreeSet<String>,
    next_id: usize,
}

impl AstMutVisitor for MirPrepRewriter<'_> {
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if matches!(stmt, Stmt::Ghost { .. }) {
            return;
        }
        walk_stmt_mut(self, stmt);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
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
                self.visit_expr_mut(&mut a.value);
            }
            self.needed_parsers.insert(rname_owned.clone());
            callee.kind = ExprKind::Ident(format!("{}__parse", rname_owned));
            return;
        }

        // 2. H10 lexical FFI scoped views (`with_bytes_slice`, `with_text_cstr`, `with_list_*_slice`)
        let mut next_id = self.next_id;
        let user_fns = self.user_non_std_ffi_fns;
        if try_rewrite_scoped_ffi_view(expr, user_fns, "__mir", true, &mut next_id, |e| {
            self.visit_expr_mut(e);
        }) {
            self.next_id = next_id;
            return;
        }

        walk_expr_mut(self, expr);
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

fn synthesize_record_parser_fn(rname: &str, layout: &RecordLayout) -> FnDecl {
    let fields: Vec<(String, TypeExpr, Vec<Expr>)> = layout
        .fields
        .iter()
        .map(|fl| (fl.name.clone(), fl.ty.clone(), fl.preds.clone()))
        .collect();
    synthesize_record_parser_fn_decl(
        format!("{}__parse", rname),
        rname,
        &fields,
        &layout.where_clauses,
        Span::default(),
    )
}

fn zero_init_expr_for_ty(ty: &TypeExpr, layouts: &LayoutTable, span: Span) -> Expr {
    let eff = layouts.layout_engine.erase_niche_option_ty(ty);
    let resolved = crate::resolve_alias_ty(&eff, &layouts.alias_bases);
    match &resolved {
        TypeExpr::Named { name, .. } if name == "Bool" => Expr::new(ExprKind::Bool(false), span),
        TypeExpr::Named { name, .. }
            if matches!(name.as_str(), "Float" | "Float64" | "Float32") =>
        {
            Expr::new(ExprKind::Float(0.0), span)
        }
        _ => mk_int(0, span),
    }
}

/// Lowers `async fn f(params...) -> R` into two synchronous `FnDecl`s:
/// 1. `fn f(params...) -> Int` (tagged `@__taut_async_ctor`): allocates the Perceus async frame,
///    stores entry-live params into frame slots, and returns the frame handle.
/// 2. `fn f__poll(__frame Int) -> Int` (tagged `@__taut_async_poll`):
///    executes the stackless state machine over `AsyncCfg` blocks using Check-Out / Check-In
///    per-state RC ownership (zero leaks / zero double-free across reused RC slots and
///    mid-flight cancellation), targeted per-state reload/spill, and M:N cooperative preemption.
fn lower_async_fn_to_sync_fns(
    f: &FnDecl,
    layouts: &LayoutTable,
    fn_ret_tys: &BTreeMap<String, Option<TypeExpr>>,
    hir: Option<&VerifiedHir>,
) -> (FnDecl, FnDecl) {
    let span = f.span;
    let cfg = build_async_cfg_preempt_all_loops(
        f,
        &layouts.alias_bases,
        &layouts.record_names,
        &layouts.enum_names,
        &layouts.enum_tags,
        fn_ret_tys,
        Some(&layouts.layout_engine),
        hir,
    );
    let fn_returns_rc = f.ret_ty.as_ref().is_some_and(|t| {
        let eff = layouts.layout_engine.erase_niche_option_ty(t);
        is_rc_type_expr(
            &eff,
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
    let entry_live: BTreeSet<&str> = cfg
        .live_at_state
        .first()
        .map(|vs| vs.iter().map(String::as_str).collect())
        .unwrap_or_default();
    for p in &f.params {
        if !entry_live.contains(p.name.as_str()) {
            continue;
        }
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
    // Declare only actually-referenced locals (spilled + active stack-only) as ordinary
    // Perceus `OwnedRc` / `Scalar` locals (zero-initialized on entry, automatically dropped
    // on `poll_fn` exit). Dead unreferenced temps (`__if_res_*`) emit zero allocas.
    let mut poll_stmts: Vec<Stmt> = Vec::new();
    for vname in &cfg.referenced_vars {
        let vty = cfg
            .var_types
            .get(vname)
            .cloned()
            .unwrap_or_else(|| named_ty("Int"));
        let init_val = zero_init_expr_for_ty(&vty, layouts, span);
        poll_stmts.push(Stmt::Let {
            name: vname.clone(),
            ty: Some(vty),
            value: init_val,
            is_mut: true,
            span,
        });
    }

    // Read canonical state IDs computed by `async_frame_opt`:
    // - state 0 -> bb case 0
    // - await poll states -> 1..=K (mapped to distinct bb cases `blocks.len() + k`)
    // - preempt resume states -> K+1.. (mapped directly to target block index)
    let base_poll_case = cfg.blocks.len() as i64;
    let mut poll_states: BTreeMap<usize, (i64, i64)> = BTreeMap::new();
    for (&bi, &pstate) in &cfg.await_states {
        let pcase = base_poll_case + (poll_states.len() as i64);
        poll_states.insert(bi, (pstate as i64, pcase));
    }
    let mut preempt_states: BTreeMap<usize, (i64, i64)> = BTreeMap::new();
    for (&bi, &rstate) in &cfg.preempt_states {
        if let AsyncCfgTerm::PreemptBackEdge(target) = cfg.blocks[bi].term {
            preempt_states.insert(bi, (rstate as i64, target as i64));
        }
    }

    // Check-Out (resume at `state_id`): reload ONLY vars live at `state_id`; for RC vars,
    // transfer ownership (+1) into the local `OwnedRc` cell and immediately zero `__frame[slot]`
    // so every RC frame slot >= 4 stays 0 while `poll_fn` runs (safe across reuse, cancel & return).
    let emit_checkout_state_slots = |state_id: usize, dst: &mut Vec<Stmt>| {
        let Some(live_vars) = cfg.live_at_state.get(state_id) else {
            return;
        };
        for vname in live_vars {
            let slot = cfg.frame_slots[vname];
            let raw_get = mk_call(
                "__taut_async_slot_get",
                vec![mk_ident("__frame", span), mk_int(slot, span)],
                span,
            );
            let is_rc = cfg.rc_vars.contains(vname);
            let rhs = if is_rc {
                mk_call("__taut_async_take_owned", vec![raw_get], span)
            } else {
                raw_get
            };
            dst.push(Stmt::Assign {
                id: NodeId::DUMMY,
                target: mk_ident(vname, span),
                op: AssignOp::Set,
                value: rhs,
                span,
            });
            if is_rc {
                dst.push(mk_expr_stmt(
                    mk_call(
                        "__taut_async_slot_set",
                        vec![mk_ident("__frame", span), mk_int(slot, span), mk_int(0, span)],
                        span,
                    ),
                    span,
                ));
            }
        }
    };

    // Check-In (suspend at `state_id`): spill ONLY vars live across `state_id`; for RC vars,
    // store an owned (+1) reference into the previously-zeroed `__frame[slot]`.
    let emit_checkin_state_slots = |state_id: usize, dst: &mut Vec<Stmt>| {
        let Some(live_vars) = cfg.live_at_state.get(state_id) else {
            return;
        };
        for vname in live_vars {
            let slot = cfg.frame_slots[vname];
            let helper = if cfg.rc_vars.contains(vname) {
                "__taut_async_slot_set_owned"
            } else {
                "__taut_async_slot_set"
            };
            dst.push(mk_expr_stmt(
                mk_call(
                    helper,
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
    // Entry (`0`) and Preempt (`rstate`) check out their exact live slots here; Await states
    // (`pstate`) defer check-out until AFTER the child future polls Ready (`1`), eliminating all
    // payload slot reloads when re-polling a still-pending child!
    let mut init_arms: Vec<MatchArm> = Vec::new();
    {
        let mut entry_stmts = Vec::new();
        emit_checkout_state_slots(0, &mut entry_stmts);
        let body = if entry_stmts.is_empty() {
            mk_int(0, span)
        } else {
            Expr::new(
                ExprKind::Block(Block {
                    stmts: entry_stmts,
                    tail: Some(Box::new(mk_int(0, span))),
                    span,
                }),
                span,
            )
        };
        init_arms.push(MatchArm {
            patterns: vec![Pattern::Int(0, span)],
            guard: None,
            body,
            span,
        });
    }
    for &(pstate, pcase) in poll_states.values() {
        init_arms.push(MatchArm {
            patterns: vec![Pattern::Int(pstate, span)],
            guard: None,
            body: mk_int(pcase, span),
            span,
        });
    }
    for &(rstate, rtarget) in preempt_states.values() {
        let mut resume_stmts = Vec::new();
        emit_checkout_state_slots(rstate as usize, &mut resume_stmts);
        let body = if resume_stmts.is_empty() {
            mk_int(rtarget, span)
        } else {
            Expr::new(
                ExprKind::Block(Block {
                    stmts: resume_stmts,
                    tail: Some(Box::new(mk_int(rtarget, span))),
                    span,
                }),
                span,
            )
        };
        init_arms.push(MatchArm {
            patterns: vec![Pattern::Int(rstate, span)],
            guard: None,
            body,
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
                emit_checkin_state_slots(rstate as usize, &mut yield_stmts);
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
                // Evaluate child_expr FIRST while all locals in `bi` are live, then check in ONLY
                // variables live across `pstate`.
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
                emit_checkin_state_slots(pstate as usize, &mut arm_stmts);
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
                // Take child result BEFORE releasing `__cf` (preserving DEF-134 ordering).
                if let Some(bname) = bind_var {
                    let raw_res = mk_call(
                        "__taut_async_slot_get",
                        vec![mk_ident("__cf", span), mk_int(2, span)],
                        span,
                    );
                    let val_expr = if cfg.rc_vars.contains(bname) {
                        mk_call("__taut_async_take_owned", vec![raw_res], span)
                    } else {
                        raw_res
                    };
                    poll_arm_stmts.push(Stmt::Assign {
                        id: NodeId::DUMMY,
                        target: mk_ident(bname, span),
                        op: AssignOp::Set,
                        value: val_expr,
                        span,
                    });
                }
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
                // Check out ONLY variables live across `pstate` (never includes `bind_var`).
                emit_checkout_state_slots(pstate as usize, &mut poll_arm_stmts);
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
                // All RC frame slots >= 4 are already 0 (checked out on entry/resume), so normal
                // completion needs zero frame-slot writes; `MirRcPlan` drops all `OwnedRc` locals!
                let ret_tmp = "__async_ret_val";
                arm_stmts.push(Stmt::Let {
                    name: ret_tmp.to_string(),
                    ty: f.ret_ty.clone().or_else(|| Some(named_ty("Int"))),
                    value: res_expr,
                    is_mut: false,
                    span,
                });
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

    let poll_fn = FnDecl {
        attrs: vec![Attr {
            name: "__taut_async_poll".to_string(),
            source_name: None,
            args: Vec::new(),
            span,
        }],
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
