use super::*;

// =========================================================================
// Shared-MIR Executable `StateMachine` Model Checker (`@verify.model_check(...)`)
// =========================================================================

#[derive(Debug, Clone)]
enum FairnessTarget {
    NameOrPred(String),
    ExactEvent(String),
}

#[derive(Debug, Clone)]
struct FairnessSpecItem {
    kind: FairnessKind,
    per_event: bool,
    target: FairnessTarget,
    span: Span,
}

pub(super) struct ExecutableModelSpec {
    machine_name: String,
    case_name: String,
    pub(super) init_fn: String,
    events_fn: String,
    pub(super) step_fn: String,
    pub(super) invariants: Vec<String>,
    witnesses: Vec<String>,
    eventually: Vec<String>,
    pub(super) leads_to: Vec<(String, String)>,
    fairness: Vec<FairnessSpecItem>,
    pub(super) max_states: usize,
    pub(super) max_depth: Option<usize>,
    pub(super) deadlock_free: bool,
    expect_violation: Option<String>,
    baseline: Option<String>,
    fault_action: Option<FairnessSpecItem>,
    span: Span,
}

fn attr_arg_name(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let base = attr_arg_name(target)?;
            Some(format!("{}.{}", base, field))
        }
        _ => None,
    }
}

fn attr_arg_name_list(expr: &Expr) -> Result<Vec<String>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                match attr_arg_name(e) {
                    Some(n) => out.push(n),
                    None => {
                        return Err((
                            e.span,
                            "expected function/invariant identifier or string in `@verify.model_check` list".into(),
                        ));
                    }
                }
            }
            Ok(out)
        }
        _ => match attr_arg_name(expr) {
            Some(n) => Ok(vec![n]),
            None => Err((
                expr.span,
                "expected list `[fn1, fn2]` or identifier in `@verify.model_check`".into(),
            )),
        },
    }
}

fn format_attr_event_expr(expr: &Expr) -> Result<String, (Span, String)> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(n.to_string()),
        ExprKind::Bool(b) => Ok(if *b { "true" } else { "false" }.into()),
        ExprKind::Str(s) => Ok(format!("{:?}", s)),
        ExprKind::Ident(s) => Ok(s.clone()),
        ExprKind::Unary { op: UnOp::Neg, expr: inner } => match &inner.kind {
            ExprKind::Int(n) => Ok((-n).to_string()),
            _ => Err((expr.span, "unsupported unary expr in `@verify.model_check` event literal".into())),
        },
        ExprKind::Call { callee, args } => {
            let cname = attr_arg_name(callee).ok_or_else(|| {
                (callee.span, "expected variant name in `@verify.model_check` event literal".into())
            })?;
            let short = cname.rsplit('.').next().unwrap_or(&cname);
            let mut parts = Vec::with_capacity(args.len());
            for a in args {
                parts.push(format_attr_event_expr(&a.value)?);
            }
            Ok(format!("{}({})", short, parts.join(", ")))
        }
        ExprKind::Tuple(es) => {
            let mut parts = Vec::with_capacity(es.len());
            for e in es {
                parts.push(format_attr_event_expr(e)?);
            }
            Ok(format!("({})", parts.join(", ")))
        }
        _ => Err((
            expr.span,
            "unsupported expression in `@verify.model_check` fairness target".into(),
        )),
    }
}

fn parse_fairness_item(expr: &Expr, kind: FairnessKind) -> Result<FairnessSpecItem, (Span, String)> {
    if let ExprKind::Call { callee, args } = &expr.kind {
        if let ExprKind::Ident(cname) = &callee.kind {
            if cname == "each" || cname == "forall" {
                if args.len() != 1 {
                    return Err((
                        expr.span,
                        format!("`{}(...)` in `@verify.model_check` expects exactly 1 argument", cname),
                    ));
                }
                let inner = &args[0].value;
                if let Some(n) = attr_arg_name(inner) {
                    return Ok(FairnessSpecItem {
                        kind,
                        per_event: true,
                        target: FairnessTarget::NameOrPred(n),
                        span: expr.span,
                    });
                }
                let ev_str = format_attr_event_expr(inner)?;
                return Ok(FairnessSpecItem {
                    kind,
                    per_event: true,
                    target: FairnessTarget::ExactEvent(ev_str),
                    span: expr.span,
                });
            }
        }
        let ev_str = format_attr_event_expr(expr)?;
        return Ok(FairnessSpecItem {
            kind,
            per_event: false,
            target: FairnessTarget::ExactEvent(ev_str),
            span: expr.span,
        });
    }
    if let Some(n) = attr_arg_name(expr) {
        return Ok(FairnessSpecItem {
            kind,
            per_event: false,
            target: FairnessTarget::NameOrPred(n),
            span: expr.span,
        });
    }
    Err((
        expr.span,
        "expected variant name, `each(Variant)`, `pred_fn`, or event literal in `weak_fair`/`strong_fair`".into(),
    ))
}

fn parse_fairness_list(expr: &Expr, kind: FairnessKind) -> Result<Vec<FairnessSpecItem>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(parse_fairness_item(e, kind)?);
            }
            Ok(out)
        }
        _ => Ok(vec![parse_fairness_item(expr, kind)?]),
    }
}

fn parse_leads_to_pair(expr: &Expr) -> Result<(String, String), (Span, String)> {
    match &expr.kind {
        ExprKind::Tuple(es) if es.len() == 2 => {
            let p = attr_arg_name(&es[0]).ok_or_else(|| {
                (es[0].span, "`leads_to` trigger must be a 1-arg pure fn name".into())
            })?;
            let q = attr_arg_name(&es[1]).ok_or_else(|| {
                (es[1].span, "`leads_to` goal must be a 1-arg pure fn name".into())
            })?;
            Ok((p, q))
        }
        _ => Err((
            expr.span,
            "`leads_to` entries must be 2-tuples `(trigger_fn, goal_fn)`".into(),
        )),
    }
}

fn parse_leads_to_list(expr: &Expr) -> Result<Vec<(String, String)>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(parse_leads_to_pair(e)?);
            }
            Ok(out)
        }
        ExprKind::Tuple(_) => Ok(vec![parse_leads_to_pair(expr)?]),
        _ => Err((
            expr.span,
            "`leads_to` must be `[(trigger_fn, goal_fn), ...]`".into(),
        )),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn parse_model_check_attr(
    attr: &Attr,
    default_machine: Option<String>,
    attached_record: Option<&str>,
    default_case: String,
    fn_ret_names: &BTreeMap<String, String>,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    fn_first_param_ty: &BTreeMap<String, String>,
    fn_second_param_ty: &BTreeMap<String, String>,
    unit_enums: &BTreeMap<String, Vec<String>>,
    plain_aliases: &BTreeMap<String, TypeExpr>,
    auto_events_out: &mut BTreeMap<String, (String, Vec<String>, Span)>,
) -> Result<ExecutableModelSpec, (Span, String)> {
    let mut machine = default_machine;
    let mut explicit_machine_span: Option<Span> = None;
    let mut case_name = default_case;
    let mut init_fn: Option<String> = None;
    let mut events_fn: Option<String> = None;
    let mut step_fn: Option<String> = None;
    let mut invariants: Vec<String> = Vec::new();
    let mut witnesses: Vec<String> = Vec::new();
    let mut eventually: Vec<String> = Vec::new();
    let mut leads_to: Vec<(String, String)> = Vec::new();
    let mut fairness: Vec<FairnessSpecItem> = Vec::new();
    let mut max_states: usize = 50_000;
    let mut max_depth: Option<usize> = None;
    let mut deadlock_free: bool = false;
    let mut expect_violation: Option<String> = None;
    let mut baseline: Option<String> = None;
    let mut fault_action: Option<FairnessSpecItem> = None;

    for arg in &attr.args {
        let Some(key) = arg.key.as_deref() else {
            return Err((
                arg.value.span,
                "`@verify.model_check` requires named arguments (`init = ..., events = ...`)".into(),
            ));
        };
        match key {
            "machine" => {
                machine = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`machine` must be a record/type name".into())
                })?);
                explicit_machine_span = Some(arg.value.span);
            }
            "name" | "case" => {
                case_name = attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`name` must be a string or identifier".into())
                })?;
            }
            "init" => {
                init_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`init` must be a pure function name".into())
                })?);
            }
            "events" => {
                events_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`events` must be a pure function name".into())
                })?);
            }
            "step" | "fault_step" => {
                step_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`step` must be a pure function name".into())
                })?);
            }
            "invariants" => {
                invariants = attr_arg_name_list(&arg.value)?;
            }
            "witnesses" => {
                witnesses = attr_arg_name_list(&arg.value)?;
            }
            "eventually" => {
                eventually = attr_arg_name_list(&arg.value)?;
            }
            "leads_to" => {
                leads_to = parse_leads_to_list(&arg.value)?;
            }
            "weak_fair" | "wf" => {
                fairness.extend(parse_fairness_list(&arg.value, FairnessKind::Weak)?);
            }
            "strong_fair" | "sf" => {
                fairness.extend(parse_fairness_list(&arg.value, FairnessKind::Strong)?);
            }
            "max_states" => {
                if let ExprKind::Int(n) = arg.value.kind {
                    if n >= 1 {
                        max_states = n as usize;
                    } else {
                        return Err((
                            arg.value.span,
                            format!("`max_states` must be >= 1, got {}", n),
                        ));
                    }
                } else {
                    return Err((
                        arg.value.span,
                        "`max_states` must be a positive integer literal".into(),
                    ));
                }
            }
            "max_depth" => {
                if let ExprKind::Int(n) = arg.value.kind {
                    if n >= 1 {
                        max_depth = Some(n as usize);
                    } else {
                        return Err((
                            arg.value.span,
                            format!("`max_depth` must be >= 1, got {}", n),
                        ));
                    }
                } else {
                    return Err((
                        arg.value.span,
                        "`max_depth` must be a positive integer literal".into(),
                    ));
                }
            }
            "deadlock_free" => {
                if let ExprKind::Bool(b) = arg.value.kind {
                    deadlock_free = b;
                } else {
                    return Err((
                        arg.value.span,
                        "`deadlock_free` must be a Bool literal (`true` or `false`)".into(),
                    ));
                }
            }
            "expect_violation" => {
                expect_violation = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (
                        arg.value.span,
                        "`expect_violation` must be an invariant/liveness property name or string".into(),
                    )
                })?);
            }
            "baseline" => {
                baseline = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (
                        arg.value.span,
                        "`baseline` must be a baseline `@verify.model_check` case name".into(),
                    )
                })?);
            }
            "fault_action" => {
                fault_action = Some(parse_fairness_item(&arg.value, FairnessKind::Weak)?);
            }
            other => {
                return Err((
                    arg.value.span,
                    format!("unknown `@verify.model_check` argument `{}`", other),
                ));
            }
        }
    }

    let raw_machine = machine
        .or_else(|| init_fn.as_deref().and_then(|n| fn_ret_names.get(n).cloned()))
        .ok_or_else(|| (attr.span, "`@verify.model_check` requires `init = <pure_fn>` or attachment to a `record`/`impl` (or `machine = TypeName`)".into()))?;
    let machine_name = if let Some(target) = plain_aliases.get(&raw_machine) {
        resolve_mc_ty_display(target, plain_aliases, None, 0)
    } else {
        raw_machine
    };
    if let Some(rec_name) = attached_record
        && machine_name != rec_name
    {
        return Err((
            explicit_machine_span.unwrap_or(attr.span),
            format!(
                "`@verify.model_check` attached to `record {}` cannot override `machine` to `{}`",
                rec_name, machine_name
            ),
        ));
    }
    let resolved_step = step_fn.unwrap_or_else(|| format!("{}.step", machine_name));
    let init_sig_ok = |cand: &str| -> bool {
        fn_meta
            .get(cand)
            .is_some_and(|&(is_pure, arity, _)| is_pure && arity == 0)
            && fn_ret_names.get(cand).is_some_and(|rt| rt == &machine_name)
    };
    let init_name = if let Some(explicit) = init_fn {
        if fn_meta
            .get(&explicit)
            .is_some_and(|&(is_pure, arity, _)| is_pure && arity == 0)
            && !fn_ret_names
                .get(&explicit)
                .is_some_and(|rt| rt == &machine_name)
        {
            return Err((
                attr.span,
                format!(
                    "`@verify.model_check` initializer `{}` must return `{}` (got `{}`)",
                    explicit,
                    machine_name,
                    fn_ret_names
                        .get(&explicit)
                        .map(|s| s.as_str())
                        .unwrap_or("Unit")
                ),
            ));
        }
        explicit
    } else {
        // Lightweight auto-discovery for `@verify.model_check` on `record` / `impl`:
        // require exact `() -> Machine` return signature on EVERY candidate and reject ambiguity.
        let assoc_cands: Vec<String> = [
            format!("{}.init", machine_name),
            format!("{}.initial", machine_name),
            format!("{}.new", machine_name),
        ]
        .into_iter()
        .filter(|c| init_sig_ok(c))
        .collect();
        if assoc_cands.len() > 1 {
            return Err((
                attr.span,
                format!(
                    "ambiguous `@verify.model_check` initializer on `{}`: multiple matching 0-arg methods {:?}; specify `init = ...` explicitly",
                    machine_name, assoc_cands
                ),
            ));
        }
        if let Some(found) = assoc_cands.into_iter().next() {
            found
        } else if init_sig_ok("init") {
            "init".to_string()
        } else {
            return Err((
                attr.span,
                format!(
                    "`@verify.model_check` on `{}` requires `init = <pure_fn>` or a 0-arg `pure fn init() {}` method",
                    machine_name, machine_name
                ),
            ));
        }
    };
    // Validate BOTH explicit and auto-discovered `events` providers against `step(self, ev EventTy)`
    // so an unrelated `events` provider returning e.g. empty `List[Int]` can never under-explore.
    let step_ev_ty = fn_second_param_ty.get(&resolved_step);
    let expected_ev_ret = step_ev_ty.map(|ev| format!("List[{}]", ev));
    let events_sig_ok = |cand: &str| -> bool {
        let Some(&(is_pure, arity, _)) = fn_meta.get(cand) else {
            return false;
        };
        if !is_pure || (arity != 0 && arity != 1) {
            return false;
        }
        if arity == 1
            && !fn_first_param_ty
                .get(cand)
                .is_some_and(|pt| pt == &machine_name)
        {
            return false;
        }
        match (&expected_ev_ret, fn_ret_names.get(cand)) {
            (Some(exp), Some(actual)) => actual == exp,
            (None, Some(actual)) => actual.starts_with("List["),
            _ => false,
        }
    };
    let events_name = if let Some(explicit) = events_fn {
        if fn_meta
            .get(&explicit)
            .is_some_and(|&(is_pure, arity, _)| is_pure && (arity == 0 || arity == 1))
            && !events_sig_ok(&explicit)
        {
            return Err((
                attr.span,
                format!(
                    "`@verify.model_check` events provider `{}` does not match required `{}` signature for `{}`",
                    explicit,
                    expected_ev_ret.as_deref().unwrap_or("List[Event]"),
                    resolved_step
                ),
            ));
        }
        explicit
    } else {
        let m_events = format!("{}.events", machine_name);
        if fn_meta.contains_key(&m_events) {
            if !events_sig_ok(&m_events) {
                return Err((
                    attr.span,
                    format!(
                        "`{}` does not match required pure `{}` signature for `{}`; fix its signature or pass `events = ...` explicitly",
                        m_events,
                        expected_ev_ret.as_deref().unwrap_or("List[Event]"),
                        resolved_step
                    ),
                ));
            }
            m_events
        } else if events_sig_ok("events") {
            "events".to_string()
        } else if let Some(ev_ty) = step_ev_ty
            && let Some(variants) = unit_enums.get(ev_ty)
            && !variants.is_empty()
        {
            let ev_slug: String = ev_ty
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                .collect();
            let base = format!("__mc_auto_events_{}__{}", machine_name, ev_slug);
            let mut synth_name = base.clone();
            let mut n = 1usize;
            while fn_meta.contains_key(&synth_name)
                || auto_events_out.get(&synth_name).is_some_and(|(p, _, _)| p != ev_ty)
            {
                synth_name = format!("{}_{}", base, n);
                n += 1;
            }
            auto_events_out
                .entry(synth_name.clone())
                .or_insert_with(|| (ev_ty.clone(), variants.clone(), attr.span));
            synth_name
        } else {
            return Err((
                attr.span,
                format!(
                    "`@verify.model_check` on `{}` requires `events = <pure_fn>`, a `{}.events()` returning `List[Event]`, or a unit `enum` event parameter on `{}`",
                    machine_name, machine_name, resolved_step
                ),
            ));
        }
    };
    if invariants.is_empty() {
        let m_inv = format!("{}.invariant", machine_name);
        if fn_meta
            .get(&m_inv)
            .is_some_and(|&(is_pure, arity, _)| is_pure && arity == 1)
            && fn_ret_names.get(&m_inv).is_some_and(|rt| rt == "Bool")
        {
            invariants.push(m_inv);
        }
    }
    if fault_action.is_some() && baseline.is_none() {
        return Err((
            attr.span,
            "`fault_action` in `@verify.model_check` requires a paired `baseline = <safe_case>`".into(),
        ));
    }
    if baseline.is_some() && expect_violation.is_none() {
        return Err((
            attr.span,
            "`baseline` in `@verify.model_check` is for paired fault negative controls and requires `expect_violation = ...`".into(),
        ));
    }

    Ok(ExecutableModelSpec {
        machine_name,
        case_name,
        init_fn: init_name,
        events_fn: events_name,
        step_fn: resolved_step,
        invariants,
        witnesses,
        eventually,
        leads_to,
        fairness,
        max_states,
        max_depth,
        deadlock_free,
        expect_violation,
        baseline,
        fault_action,
        span: attr.span,
    })
}

fn synthesize_record_where_helpers(
    program: &Program,
    target_records: &BTreeSet<String>,
    auto_events: &BTreeMap<String, (String, Vec<String>, Span)>,
) -> (Program, BTreeMap<String, Vec<(String, String, Span)>>) {
    let mut cloned = program.clone();
    for (helper_name, (enum_name, variants, sp)) in auto_events {
        let elems: Vec<Expr> = variants
            .iter()
            .map(|v| Expr {
                kind: ExprKind::Field {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(enum_name.clone()),
                        span: *sp,
                        id: Default::default(),
                    }),
                    field: v.clone(),
                },
                span: *sp,
                id: Default::default(),
            })
            .collect();
        let fdecl = FnDecl {
            attrs: Vec::new(),
            is_pub: false,
            is_pub_pkg: false,
            is_pure: true,
            is_async: false,
            is_comptime: false,
            is_test: false,
            is_ghost: false,
            is_unsafe: false,
            name: helper_name.clone(),
            type_params: Vec::new(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: Vec::new(),
            ret_ty: Some(TypeExpr::Named {
                name: "List".into(),
                version: None,
                args: vec![TypeExpr::Named {
                    name: enum_name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: *sp,
                }],
                span: *sp,
            }),
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: Some(Box::new(Expr {
                    kind: ExprKind::List(elems),
                    span: *sp,
                    id: Default::default(),
                })),
                span: *sp,
            },
            span: *sp,
        };
        cloned.items.push(Item::Fn(fdecl));
    }
    let mut where_fns: BTreeMap<String, Vec<(String, String, Span)>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            if !target_records.contains(&r.name) || r.where_clauses.is_empty() {
                continue;
            }
            for (idx, wexpr) in r.where_clauses.iter().enumerate() {
                let helper_name = format!("__mc_where_{}_{}", r.name, idx);
                let disp_name = if r.where_clauses.len() == 1 {
                    format!("{}::where", r.name)
                } else {
                    format!("{}::where#{}", r.name, idx)
                };
                // Bind every field name as `let field = self.field` so both `epoch >= 1` and `self.epoch >= 1` work!
                let mut stmts = Vec::with_capacity(r.fields.len());
                for fl in &r.fields {
                    stmts.push(Stmt::Let {
                        name: fl.name.clone(),
                        is_mut: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Field {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("self".into()),
                                    span: wexpr.span,
                                 id: Default::default() }),
                                field: fl.name.clone(),
                            },
                            span: wexpr.span,
                         id: Default::default() },
                        span: wexpr.span,
                    });
                }
                let fdecl = FnDecl {
                    attrs: Vec::new(),
                    is_pub: false,
                    is_pub_pkg: false,
                    is_pure: true,
                    is_async: false,
                    is_comptime: false,
                    is_test: false,
                    is_ghost: false,
                    is_unsafe: false,
                    name: helper_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    params: vec![ParamDecl {
                        name: "self".into(),
                        is_inout: false,
                        is_comptime: false,
                        is_variadic: false,
                        ty: TypeExpr::Named {
                            name: r.name.clone(),
                            version: None,
                            args: Vec::new(),
                            span: r.span,
                        },
                        predicate: None,
                        default: None,
                        span: r.span,
                    }],
                    ret_ty: Some(TypeExpr::Named {
                        name: "Bool".into(),
                        version: None,
                        args: Vec::new(),
                        span: wexpr.span,
                    }),
                    effects: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    decreases: Vec::new(),
                    body: Block {
                        stmts,
                        tail: Some(Box::new(wexpr.clone())),
                        span: wexpr.span,
                    },
                    span: wexpr.span,
                };
                cloned.items.push(Item::Fn(fdecl));
                where_fns
                    .entry(r.name.clone())
                    .or_default()
                    .push((disp_name, helper_name, wexpr.span));
            }
        }
    }
    (cloned, where_fns)
}

fn resolve_mc_ty_display(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>, self_ty: Option<&str>, depth: u8) -> String {
    if depth >= 8 { return ty.display_name(); }
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "Self" && args.is_empty() && let Some(st) = self_ty { return st.to_string(); }
        if args.is_empty() && let Some(target) = aliases.get(name) {
            return resolve_mc_ty_display(target, aliases, self_ty, depth + 1);
        }
        if !args.is_empty() {
            let a: Vec<String> = args.iter().map(|x| resolve_mc_ty_display(x, aliases, self_ty, depth + 1)).collect();
            return format!("{}[{}]", name, a.join(", "));
        }
    }
    ty.display_name()
}

pub(super) fn check_executable_state_machines(
    program: &Program,
    provided_comptime_props: &BTreeMap<NodeId, ComptimeTypePropVal>,
) -> Vec<ModelCheckCaseResult> {
    let mut plain_aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item
            && !ta.is_distinct && ta.type_params.is_empty()
        {
            plain_aliases.insert(ta.name.clone(), ta.base.clone());
        }
    }
    let mut fn_ret_names: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_meta: BTreeMap<String, (bool, usize, Span)> = BTreeMap::new();
    let mut fn_first_param_ty: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_second_param_ty: BTreeMap<String, String> = BTreeMap::new();
    let mut known_enum_variants: BTreeSet<String> = BTreeSet::new();
    let mut unit_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut record_where_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Record(r) => { record_where_counts.insert(r.name.clone(), r.where_clauses.len()); }
            Item::Fn(f) => {
                fn_meta.insert(f.name.clone(), (f.is_pure, f.params.len(), f.span));
                if let Some(p0) = f.params.first() { fn_first_param_ty.insert(f.name.clone(), resolve_mc_ty_display(&p0.ty, &plain_aliases, None, 0)); }
                if let Some(p1) = f.params.get(1) { fn_second_param_ty.insert(f.name.clone(), resolve_mc_ty_display(&p1.ty, &plain_aliases, None, 0)); }
                if let Some(rt) = &f.ret_ty { fn_ret_names.insert(f.name.clone(), resolve_mc_ty_display(rt, &plain_aliases, None, 0)); }
            }
            Item::Impl(imp) => {
                let tname = resolve_mc_ty_display(&imp.target_ty, &plain_aliases, None, 0);
                for m in &imp.methods {
                    let qname = format!("{}.{}", tname, m.name);
                    fn_meta.insert(qname.clone(), (m.is_pure, m.params.len(), m.span));
                    if let Some(p0) = m.params.first() { fn_first_param_ty.insert(qname.clone(), resolve_mc_ty_display(&p0.ty, &plain_aliases, Some(&tname), 0)); }
                    if let Some(p1) = m.params.get(1) { fn_second_param_ty.insert(qname.clone(), resolve_mc_ty_display(&p1.ty, &plain_aliases, Some(&tname), 0)); }
                    if let Some(rt) = &m.ret_ty { fn_ret_names.insert(qname, resolve_mc_ty_display(rt, &plain_aliases, Some(&tname), 0)); }
                }
            }
            Item::Enum(en) => {
                for v in &en.variants {
                    known_enum_variants.insert(v.name.clone());
                    known_enum_variants.insert(format!("{}.{}", en.name, v.name));
                }
                if en.type_params.is_empty()
                    && !en.variants.is_empty()
                    && en.variants.iter().all(|v| v.fields.is_empty())
                {
                    unit_enums.insert(
                        en.name.clone(),
                        en.variants.iter().map(|v| v.name.clone()).collect(),
                    );
                }
            }
            _ => {}
        }
    }

    let mut auto_events: BTreeMap<String, (String, Vec<String>, Span)> = BTreeMap::new();
    let mut specs: Vec<Result<ExecutableModelSpec, (String, String, Span, String)>> = Vec::new();
    for item in &program.items {
        match item {
            Item::Record(rec) => {
                let tname = rec.name.clone();
                let mut idx = 0usize;
                for attr in &rec.attrs {
                    if attr.name == "verify.model_check" {
                        let def_case = if idx == 0 {
                            "state_machine_safety".to_string()
                        } else {
                            format!("state_machine_safety_{}", idx)
                        };
                        idx += 1;
                        match parse_model_check_attr(
                            attr,
                            Some(tname.clone()),
                            Some(tname.as_str()),
                            def_case.clone(),
                            &fn_ret_names,
                            &fn_meta,
                            &fn_first_param_ty,
                            &fn_second_param_ty,
                            &unit_enums,
                            &plain_aliases,
                            &mut auto_events,
                        ) {
                            Ok(s) => specs.push(Ok(s)),
                            Err((sp, msg)) => specs.push(Err((tname.clone(), def_case, sp, msg))),
                        }
                    }
                }
            }
            Item::Impl(imp) => {
                let tname = resolve_mc_ty_display(&imp.target_ty, &plain_aliases, None, 0);
                let mut idx = 0usize;
                for attr in &imp.attrs {
                    if attr.name == "verify.model_check" {
                        let def_case = if idx == 0 {
                            "state_machine_safety".to_string()
                        } else {
                            format!("state_machine_safety_{}", idx)
                        };
                        idx += 1;
                        match parse_model_check_attr(
                            attr,
                            Some(tname.clone()),
                            None,
                            def_case.clone(),
                            &fn_ret_names,
                            &fn_meta,
                            &fn_first_param_ty,
                            &fn_second_param_ty,
                            &unit_enums,
                            &plain_aliases,
                            &mut auto_events,
                        ) {
                            Ok(s) => specs.push(Ok(s)),
                            Err((sp, msg)) => specs.push(Err((tname.clone(), def_case, sp, msg))),
                        }
                    }
                }
            }
            Item::Fn(f) => {
                let mut idx = 0usize;
                for attr in &f.attrs {
                    if attr.name == "verify.model_check" {
                        let def_case = if idx == 0 {
                            f.name.clone()
                        } else {
                            format!("{}_{}", f.name, idx)
                        };
                        idx += 1;
                        match parse_model_check_attr(
                            attr,
                            None,
                            None,
                            def_case.clone(),
                            &fn_ret_names,
                            &fn_meta,
                            &fn_first_param_ty,
                            &fn_second_param_ty,
                            &unit_enums,
                            &plain_aliases,
                            &mut auto_events,
                        ) {
                            Ok(s) => specs.push(Ok(s)),
                            Err((sp, msg)) => specs.push(Err((f.name.clone(), def_case, sp, msg))),
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if specs.is_empty() {
        return Vec::new();
    }

    for (synth_name, (_, _, sp)) in &auto_events {
        fn_meta.insert(synth_name.clone(), (true, 0, *sp));
    }

    let mut target_records = BTreeSet::new();
    for sp in &specs {
        if let Ok(s) = sp {
            target_records.insert(s.machine_name.clone());
        }
    }
    let (mut synth_prog, record_where_fns) =
        synthesize_record_where_helpers(program, &target_records, &auto_events);
    taut_syntax::assign_missing_node_ids(&mut synth_prog);
    let mut mir_hints = taut_mir::MirProofHints::default();
    mir_hints.comptime_type_props = provided_comptime_props.clone();
    for (nid, val) in crate::type_domain::collect_comptime_type_props(&synth_prog) {
        mir_hints.comptime_type_props.entry(nid).or_insert(val);
    }
    let mir = taut_mir::lower_program_to_mir_with_hints(&synth_prog, &mir_hints);
    let ghost_env = super::ghost_pred::GhostPredEnv::from_program(program);

    // Two-pass evaluation preserving original declaration order:
    //   Pass 1: evaluate all non-baseline cases (safety baselines & standalone expected-counterexample cases).
    //   Pass 2: evaluate paired fault negative controls (`baseline = <safe_case>`), verifying the
    //           paired baseline passed with `ExhaustiveInModel` and confirming fault traversal via live replay!
    let mut results: Vec<Option<ModelCheckCaseResult>> = vec![None; specs.len()];
    let mut baseline_map: BTreeMap<String, (&ExecutableModelSpec, usize)> = BTreeMap::new();

    for (idx, sp) in specs.iter().enumerate() {
        match sp {
            Err((proto, case, span, msg)) => {
                results[idx] = Some(unknown_case_ext(
                    proto, case, false, false, None, 0, *span, msg.clone(),
                ));
            }
            Ok(spec) if spec.baseline.is_none() => {
                let res = explore_mir_state_machine(
                    &mir, &ghost_env, spec, None, &fn_meta, &known_enum_variants,
                    record_where_fns.get(&spec.machine_name).map(|v| v.as_slice()).unwrap_or(&[]),
                    record_where_counts.get(&spec.machine_name).copied().unwrap_or(0),
                );
                results[idx] = Some(res);
                baseline_map.insert(spec.case_name.clone(), (spec, idx));
            }
            Ok(_) => {}
        }
    }

    for (idx, sp) in specs.iter().enumerate() {
        let Ok(spec) = sp else { continue };
        let Some(base_name) = spec.baseline.as_deref() else {
            continue;
        };
        let Some(&(base_spec, base_idx)) = baseline_map.get(base_name) else {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` not found (or is itself a paired negative control); fault traversal cannot be validated",
                    base_name
                ),
            ));
            continue;
        };
        let base_res = results[base_idx].as_ref().expect("baseline already evaluated");
        if base_spec.expect_violation.is_some() {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` is itself an `expect_violation` negative control; pair against a positive safety baseline instead",
                    base_name
                ),
            ));
            continue;
        }
        if !(base_res.passed && base_res.verdict == ModelCheckVerdict::ExhaustiveInModel) {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` did not pass exhaustively (verdict={}, passed={}); negative-control fault cannot be validated on a broken or incomplete baseline",
                    base_name,
                    base_res.verdict.as_str(),
                    base_res.passed
                ),
            ));
            continue;
        }
        let res = explore_mir_state_machine(
            &mir, &ghost_env, spec, Some(base_spec), &fn_meta, &known_enum_variants,
            record_where_fns.get(&spec.machine_name).map(|v| v.as_slice()).unwrap_or(&[]),
            record_where_counts.get(&spec.machine_name).copied().unwrap_or(0),
        );
        results[idx] = Some(res);
    }

    results.into_iter().map(|r| r.expect("all specs evaluated")).collect()
}

fn check_mir_fn_ready(
    mir: &taut_mir::MirProgram,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    fn_name: &str,
    allowed_arities: &[usize],
    fallback_span: Span,
    role: &str,
) -> Result<(usize, Span), (Span, String)> {
    let (is_pure, arity, span) = fn_meta.get(fn_name).copied().ok_or_else(|| {
        (
            fallback_span,
            format!("`@verify.model_check` {} function `{}` not found", role, fn_name),
        )
    })?;
    if !is_pure {
        return Err((
            span,
            format!(
                "`@verify.model_check` {} function `{}` must be declared `pure fn`",
                role, fn_name
            ),
        ));
    }
    if !allowed_arities.contains(&arity) {
        return Err((
            span,
            format!(
                "`@verify.model_check` {} function `{}` has {} param(s), expected one of {:?}",
                role, fn_name, arity, allowed_arities
            ),
        ));
    }
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| {
            (
                span,
                format!(
                    "`@verify.model_check` {} function `{}` was not lowered to MIR (generic or ghost function unsupported)",
                    role, fn_name
                ),
            )
        })?;
    if let Err(errs) = taut_mir::verify_mir_fn(mf) {
        let joined = errs
            .into_iter()
            .map(|e| e.message)
            .collect::<Vec<_>>()
            .join("; ");
        return Err((
            span,
            format!("MIR IR verification failed for `{}`: {}", fn_name, joined),
        ));
    }
    Ok((arity, span))
}

enum ResolvedFairnessMatcher {
    Variant(String),
    PredFn(String),
    ExactEvent(String),
}

enum ViolatedPropKind {
    StateInv(String),
    ActionInv(String),
    Liveness,
    Deadlock,
}

fn eval_matcher_on_event(
    mir: &taut_mir::MirProgram,
    matcher: &ResolvedFairnessMatcher,
    ev: &taut_mir::MirValue,
) -> Result<bool, String> {
    match matcher {
        ResolvedFairnessMatcher::Variant(v) => Ok(matches!(
            ev,
            taut_mir::MirValue::Enum { variant, .. } if variant == v
        )),
        ResolvedFairnessMatcher::ExactEvent(s) => Ok(ev.format_taut_expr() == *s),
        ResolvedFairnessMatcher::PredFn(pfn) => {
            match taut_mir::eval_mir_fn(mir, pfn, std::slice::from_ref(ev)) {
                Ok(taut_mir::MirValue::Bool(b)) => Ok(b),
                Ok(other) => Err(format!(
                    "event predicate `{}` returned non-Bool `{}`",
                    pfn,
                    other.format_taut_expr()
                )),
                Err(e) => Err(format!("MIR evaluation failed in event predicate `{}`: {}", pfn, e)),
            }
        }
    }
}

fn resolve_event_matcher(
    mir: &taut_mir::MirProgram,
    item: &FairnessSpecItem,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    known_enum_variants: &BTreeSet<String>,
    role: &str,
) -> Result<(String, ResolvedFairnessMatcher), (Span, String)> {
    match &item.target {
        FairnessTarget::NameOrPred(name) => {
            if let Some((true, 1, _)) = fn_meta.get(name) {
                check_mir_fn_ready(mir, fn_meta, name, &[1], item.span, role)?;
                Ok((name.clone(), ResolvedFairnessMatcher::PredFn(name.clone())))
            } else if known_enum_variants.contains(name) {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                Ok((name.clone(), ResolvedFairnessMatcher::Variant(short)))
            } else {
                Err((
                    item.span,
                    format!(
                        "unknown {} target `{}` in `@verify.model_check` (expected declared enum variant or 1-arg `pure fn(Event) -> Bool`)",
                        role, name
                    ),
                ))
            }
        }
        FairnessTarget::ExactEvent(ev_str) => {
            let vname = ev_str.split('(').next().unwrap_or(ev_str).trim();
            if !known_enum_variants.contains(vname) {
                return Err((
                    item.span,
                    format!(
                        "unknown event variant `{}` in `@verify.model_check` {} literal `{}`",
                        vname, role, ev_str
                    ),
                ));
            }
            Ok((
                ev_str.clone(),
                ResolvedFairnessMatcher::ExactEvent(ev_str.clone()),
            ))
        }
    }
}

/// Confirms via live MIR replay against the paired exhaustive baseline whether the counterexample
/// actually traversed the specified fault action / mutation (NEVER returns `true` for 0-step Init
/// violations or traces that would have violated the baseline identically!).
fn confirm_paired_fault_traversal(
    mir: &taut_mir::MirProgram,
    ghost_env: &super::ghost_pred::GhostPredEnv,
    spec: &ExecutableModelSpec,
    base_spec: &ExecutableModelSpec,
    fault_action: Option<&ResolvedFairnessMatcher>,
    stem_events: &[taut_mir::MirValue],
    cycle_events: &[taut_mir::MirValue],
    violated_kind: &ViolatedPropKind,
) -> Result<(bool, Option<String>), String> {
    // 1. A 0-step violation (Init already broken) NEVER traversed any transition or fault mutation!
    if stem_events.is_empty() && cycle_events.is_empty() {
        return Ok((
            false,
            Some(
                "counterexample violated at Init (0 steps executed); specified fault/mutation was NEVER traversed"
                    .into(),
            ),
        ));
    }

    // 2. If `fault_action` is specified, confirm at least one executed event along the trace matches it!
    if let Some(matcher) = fault_action {
        let mut hit = false;
        for ev in stem_events.iter().chain(cycle_events.iter()) {
            if eval_matcher_on_event(mir, matcher, ev)? {
                hit = true;
                break;
            }
        }
        if !hit {
            return Ok((
                false,
                Some(
                    "counterexample trace did NOT execute the specified `fault_action`"
                        .into(),
                ),
            ));
        }
        // Pure injected fault event on identical `(init, step)` (e.g. desugared legacy `protocol`
        // where baseline omits the fault event from `events()` and already passed exhaustively):
        if spec.init_fn == base_spec.init_fn && spec.step_fn == base_spec.step_fn {
            return Ok((true, None));
        }
    }

    // 3. Dual-replay the counterexample events through the paired baseline `(init_fn, step_fn)`!
    let mut b_cur = taut_mir::eval_mir_fn(mir, &base_spec.init_fn, &[])
        .map_err(|e| format!("baseline init `{}` replay failed: {}", base_spec.init_fn, e))?;
    let mut b_prev: Option<taut_mir::MirValue> = None;
    for ev in stem_events {
        let step_res = taut_mir::eval_mir_fn(
            mir,
            &base_spec.step_fn,
            &[b_cur.clone(), ev.clone()],
        )
        .map_err(|e| {
            format!(
                "baseline step `{}` replay failed on `{}`: {}",
                base_spec.step_fn,
                ev.format_taut_expr(),
                e
            )
        })?;
        match step_res {
            taut_mir::MirValue::Enum {
                variant,
                mut fields,
                ..
            } if variant == "Ok" && fields.len() == 1 => {
                b_prev = Some(b_cur);
                b_cur = fields.remove(0);
            }
            taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                // Baseline rejected a transition that the mutated machine accepted -> mutation proved!
                return Ok((true, None));
            }
            other => {
                return Err(format!(
                    "baseline step `{}` returned non-Result `{}` during fault-traversal replay",
                    base_spec.step_fn,
                    other.format_taut_expr()
                ));
            }
        }
    }

    // Baseline accepted every event in `stem_events`: check whether baseline STILL satisfies the
    // property that the mutated machine violated on this exact event sequence!
    match violated_kind {
        ViolatedPropKind::StateInv(inv_fn) => {
            match ghost_env.eval_pred(mir, inv_fn, std::slice::from_ref(&b_cur))? {
                taut_mir::MirValue::Bool(true) => Ok((true, None)),
                taut_mir::MirValue::Bool(false) => Ok((
                    false,
                    Some(format!(
                        "replaying the counterexample on paired baseline `{}` ALSO violated `{}`; mutation was not responsible for the violation",
                        base_spec.case_name, inv_fn
                    )),
                )),
                other => Err(format!(
                    "invariant `{}` returned non-Bool `{}` during baseline replay",
                    inv_fn,
                    other.format_taut_expr()
                )),
            }
        }
        ViolatedPropKind::ActionInv(ainv_fn) => {
            if let (Some(prev), Some(last_ev)) = (b_prev, stem_events.last()) {
                match ghost_env.eval_pred(mir, ainv_fn, &[prev, last_ev.clone(), b_cur])? {
                    taut_mir::MirValue::Bool(true) => Ok((true, None)),
                    taut_mir::MirValue::Bool(false) => Ok((
                        false,
                        Some(format!(
                            "replaying the counterexample on paired baseline `{}` ALSO violated action invariant `{}`",
                            base_spec.case_name, ainv_fn
                        )),
                    )),
                    other => Err(format!(
                        "action invariant `{}` returned non-Bool `{}` during baseline replay",
                        ainv_fn,
                        other.format_taut_expr()
                    )),
                }
            } else {
                Ok((false, Some("empty action counterexample trace".into())))
            }
        }
        ViolatedPropKind::Liveness => {
            // If `fault_action` already matched above, or if cycle diverges from baseline:
            if fault_action.is_some() {
                return Ok((true, None));
            }
            for ev in cycle_events {
                let step_res = taut_mir::eval_mir_fn(
                    mir,
                    &base_spec.step_fn,
                    &[b_cur.clone(), ev.clone()],
                )?;
                match step_res {
                    taut_mir::MirValue::Enum {
                        variant,
                        mut fields,
                        ..
                    } if variant == "Ok" && fields.len() == 1 => {
                        b_cur = fields.remove(0);
                    }
                    taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                        return Ok((true, None));
                    }
                    other => {
                        return Err(format!(
                            "baseline step `{}` returned non-Result `{}` during lasso replay",
                            base_spec.step_fn,
                            other.format_taut_expr()
                        ));
                    }
                }
            }
            Ok((
                false,
                Some(format!(
                    "liveness counterexample did not traverse a mutated transition relative to paired baseline `{}` (use standalone `expect_violation` without `baseline` for fairness-weakening checks)",
                    base_spec.case_name
                )),
            ))
        }
        ViolatedPropKind::Deadlock => {
            if fault_action.is_some() {
                return Ok((true, None));
            }
            Ok((
                false,
                Some(format!(
                    "deadlock counterexample did not diverge from paired baseline `{}`",
                    base_spec.case_name
                )),
            ))
        }
    }
}

fn explore_mir_state_machine(
    mir: &taut_mir::MirProgram,
    ghost_env: &super::ghost_pred::GhostPredEnv,
    spec: &ExecutableModelSpec,
    paired_baseline: Option<&ExecutableModelSpec>,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    known_enum_variants: &BTreeSet<String>,
    record_where_fns: &[(String, String, Span)],
    expected_where_count: usize,
) -> ModelCheckCaseResult {
    let expect_violation = spec.expect_violation.is_some();
    let is_paired_fault = paired_baseline.is_some() || spec.baseline.is_some();
    let exp_inv = spec.expect_violation.clone();
    let mk_unknown = |explored: usize, sp: Span, msg: String| -> ModelCheckCaseResult {
        unknown_case_ext(
            &spec.machine_name,
            &spec.case_name,
            expect_violation,
            is_paired_fault,
            exp_inv.clone(),
            explored,
            sp,
            msg,
        )
    };

    if let Err((sp, msg)) = check_mir_fn_ready(mir, fn_meta, &spec.init_fn, &[0], spec.span, "init") {
        return mk_unknown(0, sp, msg);
    }
    let events_arity = match check_mir_fn_ready(mir, fn_meta, &spec.events_fn, &[0, 1], spec.span, "events") {
        Ok((a, _)) => a,
        Err((sp, msg)) => {
            return mk_unknown(0, sp, msg);
        }
    };
    if let Err((sp, msg)) = check_mir_fn_ready(mir, fn_meta, &spec.step_fn, &[2], spec.span, "step") {
        return mk_unknown(0, sp, msg);
    }

    let resolved_fault_action = match &spec.fault_action {
        Some(fi) => match resolve_event_matcher(mir, fi, fn_meta, known_enum_variants, "fault_action") {
            Ok((_, m)) => Some(m),
            Err((sp, msg)) => return mk_unknown(0, sp, msg),
        },
        None => None,
    };

    let mut state_invs: Vec<(String, String, Span)> = Vec::new();
    let mut action_invs: Vec<(String, String, Span)> = Vec::new();
    if record_where_fns.len() != expected_where_count {
        return mk_unknown(
            0,
            spec.span,
            format!(
                "record `{}` declares {} `where` invariant(s), but only {} executable helper(s) were synthesized; refusing incomplete model check",
                spec.machine_name,
                expected_where_count,
                record_where_fns.len()
            ),
        );
    }
    for (disp, helper, sp) in record_where_fns {
        let Some(mf) = mir.functions.iter().find(|f| f.name == *helper) else {
            return mk_unknown(
                0,
                *sp,
                format!(
                    "missing MIR function `{}` for record where-clause `{}`; refusing incomplete model check",
                    helper, disp
                ),
            );
        };
        if let Err(errs) = taut_mir::verify_mir_fn(mf) {
            let joined = errs.into_iter().map(|e| e.message).collect::<Vec<_>>().join("; ");
            return mk_unknown(
                0,
                *sp,
                format!("MIR IR verification failed for record where-clause `{}`: {}", disp, joined),
            );
        }
        state_invs.push((disp.clone(), helper.clone(), *sp));
    }
    for inv in &spec.invariants {
        match ghost_env.check_pred_ready(mir, fn_meta, inv, &[1, 3], spec.span, "invariant") {
            Ok((1, sp)) => state_invs.push((inv.clone(), inv.clone(), sp)),
            Ok((3, sp)) => action_invs.push((inv.clone(), inv.clone(), sp)),
            Ok(_) => unreachable!(),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut witness_fns: Vec<(String, Span)> = Vec::new();
    for w in &spec.witnesses {
        match ghost_env.check_pred_ready(mir, fn_meta, w, &[1], spec.span, "witness") {
            Ok((_, sp)) => witness_fns.push((w.clone(), sp)),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut eventually_fns: Vec<(String, Span)> = Vec::new();
    for g in &spec.eventually {
        match ghost_env.check_pred_ready(mir, fn_meta, g, &[1], spec.span, "eventually") {
            Ok((_, sp)) => eventually_fns.push((g.clone(), sp)),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut leads_to_fns: Vec<(String, String, Span)> = Vec::new();
    for (p, q) in &spec.leads_to {
        if let Err((sp, msg)) = ghost_env.check_pred_ready(mir, fn_meta, p, &[1], spec.span, "leads_to trigger") {
            return mk_unknown(0, sp, msg);
        }
        let q_span = match ghost_env.check_pred_ready(mir, fn_meta, q, &[1], spec.span, "leads_to goal") {
            Ok((_, sp)) => sp,
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        };
        leads_to_fns.push((p.clone(), q.clone(), q_span));
    }

    // Fail-closed validation of all fairness targets BEFORE exploration!
    let mut resolved_fairness: Vec<(FairnessKind, bool, String, ResolvedFairnessMatcher, Span)> =
        Vec::new();
    for fi in &spec.fairness {
        match resolve_event_matcher(mir, fi, fn_meta, known_enum_variants, "fairness") {
            Ok((name, matcher)) => {
                resolved_fairness.push((fi.kind, fi.per_event, name, matcher, fi.span));
            }
            Err((sp, msg)) => return mk_unknown(0, sp, msg),
        }
    }

    let has_liveness = !eventually_fns.is_empty() || !leads_to_fns.is_empty();

    let init_state = match taut_mir::eval_mir_fn(mir, &spec.init_fn, &[]) {
        Ok(v) => v,
        Err(e) => {
            return mk_unknown(
                0,
                spec.span,
                format!("MIR evaluation failed in init `{}`: {}", spec.init_fn, e),
            );
        }
    };

    // Indexed state graph with parent pointers (stores exact `MirValue` events for replay confirmation!)
    let mut states: Vec<taut_mir::MirValue> = vec![init_state.clone()];
    let mut state_ids: BTreeMap<taut_mir::MirValue, usize> = BTreeMap::new();
    state_ids.insert(init_state, 0);
    let mut parents: Vec<Option<(usize, String, taut_mir::MirValue)>> = vec![None];
    let mut depths: Vec<usize> = vec![0];
    let mut edges: Vec<Vec<LabeledEdge>> = vec![Vec::new()];
    let mut actions: Vec<taut_mir::MirValue> = Vec::new();
    let mut action_ids: BTreeMap<taut_mir::MirValue, usize> = BTreeMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    queue.push_back(0);

    let mut witnesses_hit: BTreeSet<String> = BTreeSet::new();
    let mut truncated = false;
    let mut depth_truncated = false;
    let mut dropped_successors = 0usize;
    let mut transitions_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut dedup_hits = 0usize;
    let mut deadlock_states = 0usize;

    let reconstruct_path =
        |target_id: usize,
         parents: &[Option<(usize, String, taut_mir::MirValue)>],
         states: &[taut_mir::MirValue]|
         -> (Vec<String>, Vec<String>, Vec<taut_mir::MirValue>, Vec<String>) {
            let mut rev_ev = Vec::new();
            let mut rev_val = Vec::new();
            let mut rev_st = Vec::new();
            let mut cur = target_id;
            while let Some((p, lbl, val)) = &parents[cur] {
                rev_ev.push(lbl.clone());
                rev_val.push(val.clone());
                rev_st.push(states[cur].format_taut_expr());
                cur = *p;
            }
            rev_ev.reverse();
            rev_val.reverse();
            rev_st.reverse();
            let mut trace = Vec::with_capacity(rev_ev.len() + 1);
            trace.push("Init".into());
            trace.extend(rev_ev.iter().cloned());
            let mut snaps = Vec::with_capacity(rev_st.len() + 1);
            snaps.push(states[0].format_taut_expr());
            snaps.extend(rev_st);
            (trace, rev_ev, rev_val, snaps)
        };

    let make_ce = |inv_name: String,
                   aliases: &[String],
                   violated_kind: ViolatedPropKind,
                   inv_span: Span,
                   trace: Vec<String>,
                   ev_exprs: Vec<String>,
                   ev_vals: Vec<taut_mir::MirValue>,
                   cycle_ev_exprs: Vec<String>,
                   cycle_ev_vals: Vec<taut_mir::MirValue>,
                   snaps: Vec<String>,
                   explored: usize|
     -> ModelCheckCaseResult {
        let inv_matches = match &exp_inv {
            Some(expected) => {
                expected == "*"
                    || &inv_name == expected
                    || aliases.iter().any(|a| a == expected)
            }
            None => false,
        };
        if let Some(base_spec) = paired_baseline {
            // Paired fault negative control: ONLY report `fault_traversed: Some(true)` and
            // `passed: true` when live replay against the exhausted baseline proves the
            // mutation/fault was actually traversed (never on 0-step Init violations!).
            let (traversed, trav_reason) = match confirm_paired_fault_traversal(
                mir,
                ghost_env,
                spec,
                base_spec,
                resolved_fault_action.as_ref(),
                &ev_vals,
                &cycle_ev_vals,
                &violated_kind,
            ) {
                Ok(res) => res,
                Err(e) => return mk_unknown(explored, inv_span, e),
            };
            let (passed, reason) = if !inv_matches {
                (
                    false,
                    Some(format!(
                        "violated property `{}`, but paired negative control expected `{}`",
                        inv_name,
                        exp_inv.as_deref().unwrap_or("")
                    )),
                )
            } else if !traversed {
                (
                    false,
                    trav_reason.or_else(|| {
                        Some(format!(
                            "violated `{}`, but paired fault/mutation was NOT confirmed traversed on replay",
                            inv_name
                        ))
                    }),
                )
            } else {
                (true, None)
            };
            return ModelCheckCaseResult {
                protocol: spec.machine_name.clone(),
                case_name: spec.case_name.clone(),
                expect_violation,
                passed,
                verdict: ModelCheckVerdict::CounterexampleFound,
                states_explored: explored,
                transitions_explored: 0,
                max_depth_reached: 0,
                dedup_hits: 0,
                deadlock_states: 0,
                violated_invariant: Some(inv_name),
                expected_invariant: exp_inv.clone(),
                fault_traversed: Some(traversed),
                reason,
                diagnostic_span: Some(inv_span),
                counterexample_trace: trace,
                counterexample_events: ev_exprs,
                counterexample_cycle_events: cycle_ev_exprs,
                counterexample_states: snaps,
            };
        }

        // Standalone `expect_violation` (no paired baseline) OR normal positive safety/liveness check:
        // `expect_violation` accurately means "found specified counterexample", NEVER fabricates
        // `fault_traversed: Some(true)`!
        let (passed, reason) = match &exp_inv {
            Some(expected) => {
                if inv_matches {
                    (true, None)
                } else {
                    (
                        false,
                        Some(format!(
                            "violated property `{}`, but expected counterexample for `{}`",
                            inv_name, expected
                        )),
                    )
                }
            }
            None => (
                false,
                Some(format!(
                    "executable state-machine property `{}` violated in `{}`",
                    inv_name, spec.machine_name
                )),
            ),
        };
        ModelCheckCaseResult {
            protocol: spec.machine_name.clone(),
            case_name: spec.case_name.clone(),
            expect_violation,
            passed,
            verdict: ModelCheckVerdict::CounterexampleFound,
            states_explored: explored,
            transitions_explored: 0,
            max_depth_reached: 0,
            dedup_hits: 0,
            deadlock_states: 0,
            violated_invariant: Some(inv_name),
            expected_invariant: exp_inv.clone(),
            fault_traversed: None,
            reason,
            diagnostic_span: Some(inv_span),
            counterexample_trace: trace,
            counterexample_events: ev_exprs,
            counterexample_cycle_events: cycle_ev_exprs,
            counterexample_states: snaps,
        }
    };

    while let Some(u) = queue.pop_front() {
        let state = states[u].clone();
        let cur_depth = depths[u];
        if cur_depth > max_depth_reached {
            max_depth_reached = cur_depth;
        }

        // 1. Check all single-state invariants & record `where` clauses
        for (inv_disp, inv_fn, inv_span) in &state_invs {
            match ghost_env.eval_pred(mir, inv_fn, std::slice::from_ref(&state)) {
                Ok(taut_mir::MirValue::Bool(true)) => {}
                Ok(taut_mir::MirValue::Bool(false)) => {
                    let (trace, ev_exprs, ev_vals, snaps) = reconstruct_path(u, &parents, &states);
                    return make_ce(
                        inv_disp.clone(),
                        &[],
                        ViolatedPropKind::StateInv(inv_fn.clone()),
                        *inv_span,
                        trace,
                        ev_exprs,
                        ev_vals,
                        Vec::new(),
                        Vec::new(),
                        snaps,
                        states.len(),
                    );
                }
                Ok(other) => {
                    return mk_unknown(
                        states.len(),
                        *inv_span,
                        format!(
                            "invariant `{}` returned non-Bool `{}`",
                            inv_disp,
                            other.format_taut_expr()
                        ),
                    );
                }
                Err(e) => {
                    return mk_unknown(
                        states.len(),
                        *inv_span,
                        format!("MIR evaluation failed in invariant `{}`: {}", inv_disp, e),
                    );
                }
            }
        }

        // 2. Track witness reachability
        for (w_fn, w_span) in &witness_fns {
            if !witnesses_hit.contains(w_fn) {
                match ghost_env.eval_pred(mir, w_fn, std::slice::from_ref(&state)) {
                    Ok(taut_mir::MirValue::Bool(true)) => {
                        witnesses_hit.insert(w_fn.clone());
                    }
                    Ok(taut_mir::MirValue::Bool(false)) => {}
                    Ok(other) => {
                        return mk_unknown(
                            states.len(),
                            *w_span,
                            format!(
                                "witness `{}` returned non-Bool `{}`",
                                w_fn,
                                other.format_taut_expr()
                            ),
                        );
                    }
                    Err(e) => {
                        return mk_unknown(
                            states.len(),
                            *w_span,
                            format!("MIR evaluation failed in witness `{}`: {}", w_fn, e),
                        );
                    }
                }
            }
        }

        // 3. Enumerate finite input events from `events()` or `events(state)`
        let ev_args: Vec<taut_mir::MirValue> = if events_arity == 0 {
            Vec::new()
        } else {
            vec![state.clone()]
        };
        let ev_list = match taut_mir::eval_mir_fn(mir, &spec.events_fn, &ev_args) {
            Ok(taut_mir::MirValue::List(xs)) => xs,
            Ok(other) => {
                return mk_unknown(
                    states.len(),
                    spec.span,
                    format!(
                        "`events` function `{}` returned non-List `{}`",
                        spec.events_fn,
                        other.format_taut_expr()
                    ),
                );
            }
            Err(e) => {
                return mk_unknown(
                    states.len(),
                    spec.span,
                    format!("MIR evaluation failed in events `{}`: {}", spec.events_fn, e),
                );
            }
        };

        // 4. Execute the EXACT production `step(state, ev)` over shared MIR!
        let mut enabled_from_u = 0usize;
        for ev in ev_list {
            let ev_expr = ev.format_taut_expr();
            let step_res = match taut_mir::eval_mir_fn(
                mir,
                &spec.step_fn,
                &[state.clone(), ev.clone()],
            ) {
                Ok(v) => v,
                Err(e) => {
                    return mk_unknown(
                        states.len(),
                        spec.span,
                        format!(
                            "MIR evaluation failed in `{}` on event `{}`: {}",
                            spec.step_fn, ev_expr, e
                        ),
                    );
                }
            };
            match step_res {
                taut_mir::MirValue::Enum {
                    variant,
                    mut fields,
                    ..
                } if variant == "Ok" && fields.len() == 1 => {
                    enabled_from_u += 1;
                    transitions_explored += 1;
                    let next = fields.remove(0);

                    // Check all two-state action invariants `(prev, ev, next) -> Bool`
                    for (ainv_disp, ainv_fn, ainv_span) in &action_invs {
                        match ghost_env.eval_pred(
                            mir,
                            ainv_fn,
                            &[state.clone(), ev.clone(), next.clone()],
                        ) {
                            Ok(taut_mir::MirValue::Bool(true)) => {}
                            Ok(taut_mir::MirValue::Bool(false)) => {
                                let (mut trace, mut evs, mut ev_vals, mut snaps) =
                                    reconstruct_path(u, &parents, &states);
                                trace.push(ev_expr.clone());
                                evs.push(ev_expr.clone());
                                ev_vals.push(ev.clone());
                                snaps.push(next.format_taut_expr());
                                return make_ce(
                                    ainv_disp.clone(),
                                    &[],
                                    ViolatedPropKind::ActionInv(ainv_fn.clone()),
                                    *ainv_span,
                                    trace,
                                    evs,
                                    ev_vals,
                                    Vec::new(),
                                    Vec::new(),
                                    snaps,
                                    states.len(),
                                );
                            }
                            Ok(other) => {
                                return mk_unknown(
                                    states.len(),
                                    *ainv_span,
                                    format!(
                                        "action invariant `{}` returned non-Bool `{}`",
                                        ainv_disp,
                                        other.format_taut_expr()
                                    ),
                                );
                            }
                            Err(e) => {
                                return mk_unknown(
                                    states.len(),
                                    *ainv_span,
                                    format!(
                                        "MIR evaluation failed in action invariant `{}`: {}",
                                        ainv_disp, e
                                    ),
                                );
                            }
                        }
                    }

                    let v_id = if let Some(&existing) = state_ids.get(&next) {
                        dedup_hits += 1;
                        existing
                    } else {
                        if let Some(md) = spec.max_depth {
                            if cur_depth + 1 > md {
                                depth_truncated = true;
                                dropped_successors += 1;
                                continue;
                            }
                        }
                        if states.len() >= spec.max_states {
                            truncated = true;
                            dropped_successors += 1;
                            continue;
                        }
                        let nid = states.len();
                        state_ids.insert(next.clone(), nid);
                        states.push(next);
                        parents.push(Some((u, ev_expr.clone(), ev.clone())));
                        depths.push(cur_depth + 1);
                        edges.push(Vec::new());
                        queue.push_back(nid);
                        nid
                    };

                    if has_liveness {
                        let aid = if let Some(&a) = action_ids.get(&ev) {
                            a
                        } else {
                            let na = actions.len();
                            action_ids.insert(ev.clone(), na);
                            actions.push(ev);
                            na
                        };
                        edges[u].push(LabeledEdge {
                            to: v_id,
                            label: ev_expr,
                            action_id: aid,
                        });
                    }
                }
                taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                    // Cleanly rejected / disabled event in this state (ADR-0004 §3).
                }
                other => {
                    return mk_unknown(
                        states.len(),
                        spec.span,
                        format!(
                            "`{}` must return `Result[Self, Rejection]` (`Ok`/`Err`), got `{}`",
                            spec.step_fn,
                            other.format_taut_expr()
                        ),
                    );
                }
            }
        }

        if enabled_from_u == 0 {
            deadlock_states += 1;
            if spec.deadlock_free {
                let (trace, ev_exprs, ev_vals, snaps) = reconstruct_path(u, &parents, &states);
                let mut res = make_ce(
                    "DeadlockFree".into(),
                    &[],
                    ViolatedPropKind::Deadlock,
                    spec.span,
                    trace,
                    ev_exprs,
                    ev_vals,
                    Vec::new(),
                    Vec::new(),
                    snaps,
                    states.len(),
                );
                res.transitions_explored = transitions_explored;
                res.max_depth_reached = max_depth_reached;
                res.dedup_hits = dedup_hits;
                res.deadlock_states = deadlock_states;
                return res;
            }
        }
    }

    if depth_truncated {
        let mut res = mk_unknown(
            states.len(),
            spec.span,
            format!(
                "executable StateMachine depth budget exhausted at max_depth={} ({} unexplored successor edge(s) truncated); verdict is Unknown",
                spec.max_depth.unwrap_or(0),
                dropped_successors
            ),
        );
        res.transitions_explored = transitions_explored;
        res.max_depth_reached = max_depth_reached;
        res.dedup_hits = dedup_hits;
        res.deadlock_states = deadlock_states;
        return res;
    }

    if truncated {
        let mut res = mk_unknown(
            states.len(),
            spec.span,
            format!(
                "executable StateMachine budget exhausted at {} states ({} unexplored successor edge(s) truncated); verdict is Unknown",
                spec.max_states, dropped_successors
            ),
        );
        res.transitions_explored = transitions_explored;
        res.max_depth_reached = max_depth_reached;
        res.dedup_hits = dedup_hits;
        res.deadlock_states = deadlock_states;
        return res;
    }

    // 5. True Tarjan-SCC / Emerson-Lei Fair-Cycle Liveness Verification (`eventually` & `leads_to`)
    if has_liveness {
        // Expand each fairness spec item into concrete existential or universal constraints.
        let mut constraints: Vec<FairnessConstraint> = Vec::new();
        for (kind, per_event, name, matcher, fspan) in &resolved_fairness {
            let mut matching: BTreeSet<usize> = BTreeSet::new();
            for (aid, act_val) in actions.iter().enumerate() {
                let matched = match eval_matcher_on_event(mir, matcher, act_val) {
                    Ok(b) => b,
                    Err(e) => return mk_unknown(states.len(), *fspan, e),
                };
                if matched {
                    matching.insert(aid);
                }
            }
            if *per_event {
                for aid in matching {
                    constraints.push(FairnessConstraint {
                        name: format!("{}:{}", name, actions[aid].format_taut_expr()),
                        kind: *kind,
                        matching_actions: BTreeSet::from([aid]),
                    });
                }
            } else {
                constraints.push(FairnessConstraint {
                    name: name.clone(),
                    kind: *kind,
                    matching_actions: matching,
                });
            }
        }

        let eval_state_mask = |fn_name: &str, fspan: Span| -> Result<Vec<bool>, ModelCheckCaseResult> {
            let mut mask = Vec::with_capacity(states.len());
            for st in &states {
                match ghost_env.eval_pred(mir, fn_name, std::slice::from_ref(st)) {
                    Ok(taut_mir::MirValue::Bool(b)) => mask.push(b),
                    Ok(other) => {
                        return Err(mk_unknown(
                            states.len(),
                            fspan,
                            format!(
                                "liveness predicate `{}` returned non-Bool `{}`",
                                fn_name,
                                other.format_taut_expr()
                            ),
                        ));
                    }
                    Err(e) => {
                        return Err(mk_unknown(
                            states.len(),
                            fspan,
                            format!("MIR evaluation failed in liveness predicate `{}`: {}", fn_name, e),
                        ));
                    }
                }
            }
            Ok(mask)
        };

        let resolve_edge_vals = |st_seq: &[usize], ev_lbls: &[String]| -> Vec<taut_mir::MirValue> {
            let mut vals = Vec::with_capacity(ev_lbls.len());
            for (idx, lbl) in ev_lbls.iter().enumerate() {
                if idx + 1 < st_seq.len() {
                    let from = st_seq[idx];
                    let to = st_seq[idx + 1];
                    if let Some(e) = edges[from].iter().find(|e| e.to == to && e.label == *lbl) {
                        vals.push(actions[e.action_id].clone());
                    }
                }
            }
            vals
        };

        let format_lasso = |lasso: LassoCounterexample| -> (
            Vec<String>,
            Vec<String>,
            Vec<taut_mir::MirValue>,
            Vec<String>,
            Vec<taut_mir::MirValue>,
            Vec<String>,
        ) {
            let stem_vals = resolve_edge_vals(&lasso.stem_states, &lasso.stem_edges);
            let cycle_vals = resolve_edge_vals(&lasso.cycle_states, &lasso.cycle_edges);
            let mut trace = vec!["Init".to_string()];
            trace.extend(lasso.stem_edges.iter().cloned());
            if lasso.is_stuttering {
                trace.push("<STUTTER>".to_string());
            } else {
                trace.push("<CYCLE_START>".to_string());
                trace.extend(lasso.cycle_edges.iter().cloned());
                trace.push("<CYCLE_END>".to_string());
            }
            let mut snaps: Vec<String> = lasso
                .stem_states
                .iter()
                .map(|&id| states[id].format_taut_expr())
                .collect();
            if !lasso.is_stuttering {
                for &id in lasso.cycle_states.iter().skip(1) {
                    snaps.push(states[id].format_taut_expr());
                }
            }
            (trace, lasso.stem_edges, stem_vals, lasso.cycle_edges, cycle_vals, snaps)
        };

        // 5a. Check `eventually = [goal_fn]` (`<> goal`)
        for (goal_fn, gspan) in &eventually_fns {
            let goal_mask = match eval_state_mask(goal_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            if let Some(lasso) = find_fair_liveness_counterexample(
                states.len(),
                0,
                &edges,
                &[0],
                &goal_mask,
                &constraints,
                true,
            ) {
                let (trace, stem_evs, stem_vals, cycle_evs, cycle_vals, snaps) = format_lasso(lasso);
                let prop_name = format!("eventually::{}", goal_fn);
                return make_ce(
                    prop_name,
                    &[goal_fn.clone()],
                    ViolatedPropKind::Liveness,
                    *gspan,
                    trace,
                    stem_evs,
                    stem_vals,
                    cycle_evs,
                    cycle_vals,
                    snaps,
                    states.len(),
                );
            }
        }

        // 5b. Check `leads_to = [(trig_fn, goal_fn)]` (`trig ~> goal`)
        for (trig_fn, goal_fn, gspan) in &leads_to_fns {
            let trig_mask = match eval_state_mask(trig_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            let goal_mask = match eval_state_mask(goal_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            let start_states: Vec<usize> = (0..states.len())
                .filter(|&u| trig_mask[u] && !goal_mask[u])
                .collect();
            if let Some(lasso) = find_fair_liveness_counterexample(
                states.len(),
                0,
                &edges,
                &start_states,
                &goal_mask,
                &constraints,
                true,
            ) {
                let (trace, stem_evs, stem_vals, cycle_evs, cycle_vals, snaps) = format_lasso(lasso);
                let short_pair = format!("{}~>{}", trig_fn, goal_fn);
                let prop_name = format!("leads_to::{}", short_pair);
                return make_ce(
                    prop_name,
                    &[short_pair, goal_fn.clone()],
                    ViolatedPropKind::Liveness,
                    *gspan,
                    trace,
                    stem_evs,
                    stem_vals,
                    cycle_evs,
                    cycle_vals,
                    snaps,
                    states.len(),
                );
            }
        }
    }

    // 6. Check reachability witnesses on safe exhaustive runs
    if !expect_violation {
        for (w_fn, w_span) in &witness_fns {
            if !witnesses_hit.contains(w_fn) {
                return ModelCheckCaseResult {
                    protocol: spec.machine_name.clone(),
                    case_name: spec.case_name.clone(),
                    expect_violation: false,
                    passed: false,
                    verdict: ModelCheckVerdict::CounterexampleFound,
                    states_explored: states.len(),
                    transitions_explored,
                    max_depth_reached,
                    dedup_hits,
                    deadlock_states,
                    violated_invariant: Some(format!("witness::{}", w_fn)),
                    expected_invariant: None,
                    fault_traversed: None,
                    reason: Some(format!(
                        "reachability witness `{}` was NEVER satisfied across all {} reachable states",
                        w_fn,
                        states.len()
                    )),
                    diagnostic_span: Some(*w_span),
                    counterexample_trace: Vec::new(),
                    counterexample_events: Vec::new(),
                    counterexample_cycle_events: Vec::new(),
                    counterexample_states: Vec::new(),
                };
            }
        }
    }

    let (passed, reason, span) = if let Some(expected) = &exp_inv {
        (
            false,
            Some(format!(
                "expected counterexample violating `{}`, but all {} reachable states satisfied every safety and liveness property",
                expected,
                states.len()
            )),
            Some(spec.span),
        )
    } else {
        (true, None, None)
    };

    ModelCheckCaseResult {
        protocol: spec.machine_name.clone(),
        case_name: spec.case_name.clone(),
        expect_violation,
        passed,
        verdict: ModelCheckVerdict::ExhaustiveInModel,
        states_explored: states.len(),
        transitions_explored,
        max_depth_reached,
        dedup_hits,
        deadlock_states,
        violated_invariant: None,
        expected_invariant: exp_inv,
        fault_traversed: if is_paired_fault { Some(false) } else { None },
        reason,
        diagnostic_span: span,
        counterexample_trace: Vec::new(),
        counterexample_events: Vec::new(),
        counterexample_cycle_events: Vec::new(),
        counterexample_states: Vec::new(),
    }
}

