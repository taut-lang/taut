use super::*;

#[test]
fn substitute_alpha_renames_match_pattern_phase_and_for_invariants() {
    // 1. Match pattern capture: substituting `x -> n` into `{ let y = match 0 { n => x }; y }`
    //    MUST alpha-rename pattern binder `n` to `__alpha_n_0` so `x` becomes free `n`, NOT 0!
    let p = taut_syntax::parse("fn t(x Int) Int { let y = match 0 { n => x }\n y }").unwrap();
    let Item::Fn(f) = &p.items[0] else { unreachable!() };
    let blk_expr = Expr::new(ExprKind::Block(f.body.clone()), Span::default());
    let mut map = BTreeMap::new();
    map.insert("x".into(), Expr::new(ExprKind::Ident("n".into()), Span::default()));
    let sub = substitute_expr_idents(&blk_expr, &map);
    let ExprKind::Block(sb) = &sub.kind else { unreachable!() };
    let Stmt::Let { value, .. } = &sb.stmts[0] else { unreachable!() };
    let ExprKind::Match { arms, .. } = &value.kind else { unreachable!() };
    assert!(
        matches!(&arms[0].patterns[0], Pattern::Ident(b, _) if b != "n" && b.starts_with("__alpha_n_")),
        "R6 #4: match pattern binder `n` MUST be alpha-renamed under `x -> n`, got: {:?}",
        arms[0].patterns[0]
    );
    assert!(
        matches!(&arms[0].body.kind, ExprKind::Ident(s) if s == "n"),
        "R6 #4: substituted body `x` MUST refer to free caller `n`, got: {:?}",
        arms[0].body.kind
    );

    // 2. `Stmt::Phase` target substitution: `x -> y` MUST rename `Phase.target` too!
    let phase_blk = Block {
        stmts: vec![Stmt::Phase {
            target: "x".into(),
            body: Block { stmts: vec![], tail: None, span: Span::default() },
            span: Span::default(),
        }],
        tail: None,
        span: Span::default(),
    };
    let mut pmap = BTreeMap::new();
    pmap.insert("x".into(), Expr::new(ExprKind::Ident("y".into()), Span::default()));
    let sub_phase = substitute_block_idents(&phase_blk, &pmap);
    assert!(
        matches!(&sub_phase.stmts[0], Stmt::Phase { target, .. } if target == "y"),
        "R6 #4: `Stmt::Phase` target MUST substitute `x -> y`, got: {:?}",
        sub_phase.stmts[0]
    );

    // 3. `Stmt::For` freshness MUST avoid identifiers already present in `invariants`/`decreases`!
    let for_blk = Block {
        stmts: vec![Stmt::For {
            label: None,
            binding: ForBinding::Ident("n".into()),
            iter: Expr::new(ExprKind::Int(0), Span::default()),
            step: None,
            invariants: vec![Expr::new(ExprKind::Ident("__alpha_n_0".into()), Span::default())],
            decreases: Some(Box::new(Expr::new(ExprKind::Ident("x".into()), Span::default()))),
            body: Block { stmts: vec![], tail: None, span: Span::default() },
            span: Span::default(),
        }],
        tail: None,
        span: Span::default(),
    };
    let sub_for = substitute_block_idents(&for_blk, &map);
    let Stmt::For { binding, decreases, .. } = &sub_for.stmts[0] else { unreachable!() };
    assert!(
        matches!(binding, ForBinding::Ident(b) if b != "n" && b != "__alpha_n_0"),
        "R6 #4: `Stmt::For` alpha-renaming MUST avoid `__alpha_n_0` in invariants, got: {:?}",
        binding
    );
    assert!(
        matches!(decreases.as_deref().map(|e| &e.kind), Some(ExprKind::Ident(s)) if s == "n"),
        "R6 #4: `Stmt::For` decreases `x` MUST substitute to free `n`, got: {:?}",
        decreases
    );

    // 4. Round-7 P0-2: Alpha-renaming a callable lambda param / pattern / local binder MUST
    //    also rename direct identifier callees (`|n fn(Int) Int| n(x)` with `x -> n` MUST
    //    produce `|__alpha_n_0 fn(Int) Int| __alpha_n_0(n)`!), while leaving free functions
    //    unchanged by ordinary parameter substitutions.
    let p_lam = taut_syntax::parse(
        "fn f(x Int) fn(fn(Int) Int) Int { |n fn(Int) Int| n(x) }",
    )
    .unwrap();
    let Item::Fn(flam) = &p_lam.items[0] else { unreachable!() };
    let lam_expr = flam.body.tail.as_deref().unwrap();
    let sub_lam = substitute_expr_idents(lam_expr, &map);
    let ExprKind::Lambda { params, body, .. } = &sub_lam.kind else { unreachable!() };
    let renamed_param = &params[0].name;
    assert!(
        renamed_param != "n" && renamed_param.starts_with("__alpha_n_"),
        "R7 P0-2: lambda param `n` MUST be alpha-renamed under `x -> n`, got: {:?}",
        params
    );
    let ExprKind::Call { callee, args } = &body.kind else { unreachable!() };
    assert!(
        matches!(&callee.kind, ExprKind::Ident(c) if c == renamed_param),
        "R7 P0-2: callable lambda binder callee `n(...)` MUST be renamed to `{}`, got: {:?}",
        renamed_param,
        callee.kind
    );
    assert!(
        matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n"),
        "R7 P0-2: call arg `x` MUST substitute to free `n`, got: {:?}",
        args[0].value.kind
    );

    // 5. Round-7 P0-2: Callable local `let n = g; n(x)` with `x -> n` MUST rename `n(x)` to
    //    `__alpha_n_0(n)` while leaving un-bound free function call `free_fn(x)` intact!
    let p_loc = taut_syntax::parse(
        "fn f(x Int, g fn(Int) Int) Int { let n = g\n n(x) + free_fn(x) }",
    )
    .unwrap();
    let Item::Fn(floc) = &p_loc.items[0] else { unreachable!() };
    let loc_blk = substitute_block_idents(&floc.body, &map);
    let Stmt::Let { name: loc_n, .. } = &loc_blk.stmts[0] else { unreachable!() };
    assert!(
        loc_n != "n" && loc_n.starts_with("__alpha_n_"),
        "R7 P0-2: local `let n` MUST be alpha-renamed under `x -> n`, got: {}",
        loc_n
    );
    let ExprKind::Binary { left, right, .. } = &loc_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    assert!(
        matches!(&left.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == loc_n) && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R7 P0-2: callable local `n(x)` MUST become `{}(n)`, got: {:?}",
        loc_n,
        left.kind
    );
    assert!(
        matches!(&right.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == "free_fn") && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R7 P0-2: free function `free_fn(x)` MUST remain `free_fn(n)`, got: {:?}",
        right.kind
    );

    // 6. Round-7 P0-2: Callable match pattern binder `match g { n => n(x) }` under `x -> n`!
    let p_pat = taut_syntax::parse(
        "fn f(x Int, g fn(Int) Int) Int { match g { n => n(x) } }",
    )
    .unwrap();
    let Item::Fn(fpat) = &p_pat.items[0] else { unreachable!() };
    let sub_pat = substitute_expr_idents(fpat.body.tail.as_deref().unwrap(), &map);
    let ExprKind::Match { arms, .. } = &sub_pat.kind else { unreachable!() };
    let Pattern::Ident(pat_n, _) = &arms[0].patterns[0] else { unreachable!() };
    assert!(
        pat_n != "n" && pat_n.starts_with("__alpha_n_"),
        "R7 P0-2: callable pattern binder `n` MUST be alpha-renamed, got: {}",
        pat_n
    );
    assert!(
        matches!(&arms[0].body.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == pat_n) && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R7 P0-2: callable pattern `n(x)` MUST become `{}(n)`, got: {:?}",
        pat_n,
        arms[0].body.kind
    );

    // 7. Round-8 P0-2: Non-callable local `let n = 0; n(x) + n` and generic free call
    //    `let n = g; n[Int](x)` MUST NOT rewrite the free function callee `n`!
    let p_free_same = taut_syntax::parse(
        "fn f(x Int) Int { let n = 0\n n(x) + n }",
    )
    .unwrap();
    let Item::Fn(ffree) = &p_free_same.items[0] else { unreachable!() };
    let free_blk = substitute_block_idents(&ffree.body, &map);
    let Stmt::Let { name: free_loc_n, .. } = &free_blk.stmts[0] else { unreachable!() };
    assert!(
        free_loc_n != "n" && free_loc_n.starts_with("__alpha_n_"),
        "R8 P0-2: non-callable `let n = 0` MUST still alpha-rename its binder, got: {}",
        free_loc_n
    );
    let ExprKind::Binary { left: f_lhs, right: f_rhs, .. } = &free_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    assert!(
        matches!(&f_lhs.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == "n") && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R8 P0-2: same-name free function call `n(x)` after non-callable `let n = 0` MUST stay `n(n)`, got: {:?}",
        f_lhs.kind
    );
    assert!(
        matches!(&f_rhs.kind, ExprKind::Ident(v) if v == free_loc_n),
        "R8 P0-2: value use of `n` after `let n = 0` MUST still rename to `{}`, got: {:?}",
        free_loc_n,
        f_rhs.kind
    );

    let p_gen = taut_syntax::parse(
        "fn f(x Int, g fn(Int) Int) Int { let n = g\n n[Int](x) }",
    )
    .unwrap();
    let Item::Fn(fgen) = &p_gen.items[0] else { unreachable!() };
    let gen_blk = substitute_block_idents(&fgen.body, &map);
    let ExprKind::Call { callee: gen_callee, args: gen_args } = &gen_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    assert!(
        matches!(&gen_callee.kind, ExprKind::GenericInst { expr, .. } if matches!(&expr.kind, ExprKind::Ident(c) if c == "n")),
        "R8 P0-2: generic free call `n[Int](x)` MUST NEVER rename callee `n`, got: {:?}",
        gen_callee.kind
    );
    assert!(
        matches!(&gen_args[0].value.kind, ExprKind::Ident(a) if a == "n"),
        "R8 P0-2: generic call arg `x` MUST substitute to `n`, got: {:?}",
        gen_args[0].value.kind
    );

    // 8. Round-9 P0-3: Tuple-pattern callable binder `match (g, 0) { (n, _) => n(x) }` MUST
    //    keep `n` callable (`__alpha_n_0(n)`), AND `let n = 0usize; n(x) + n` MUST keep free `n(n)`!
    let p_tup = taut_syntax::parse(
        "fn f(x Int, g fn(Int) Int) Int { match (g, 0) { (n, _) => n(x) } }",
    )
    .unwrap();
    let Item::Fn(ftup) = &p_tup.items[0] else { unreachable!() };
    let tup_nc = non_callable_idents_from_fn_decl(ftup);
    let tup_blk = substitute_block_idents_with_non_callable(&ftup.body, &map, &tup_nc);
    let ExprKind::Match { arms: tarms, .. } = &tup_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    let Pattern::Tuple(tpats, _) = &tarms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(tup_n, _) = &tpats[0] else { unreachable!() };
    assert!(
        tup_n != "n" && tup_n.starts_with("__alpha_n_"),
        "R9 P0-3: tuple pattern binder `n` MUST alpha-rename, got: {}",
        tup_n
    );
    assert!(
        matches!(&tarms[0].body.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == tup_n)
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R9 P0-3: callable tuple pattern binder `n(x)` MUST become `{}(n)`, got: {:?}",
        tup_n,
        tarms[0].body.kind
    );
    let p_usz = taut_syntax::parse("fn f(x Int) Int { let n = 0usize\n n(x) }").unwrap();
    let Item::Fn(fusz) = &p_usz.items[0] else { unreachable!() };
    let usz_blk = substitute_block_idents(&fusz.body, &map);
    assert!(
        matches!(&usz_blk.tail.as_deref().unwrap().kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R9 P0-3: `let n = 0usize; n(x)` MUST preserve free callee `n(n)`, got: {:?}",
        usz_blk.tail
    );

    // 9. Round-10 P0-3: Scalar-typed tuple element `fn f(x Int, g Int) { match (g, 0) { (n, _) => n(x) + n } }`
    //    MUST alpha-rename value `n` to `__alpha_n_0` while preserving free-function call `n(n)`!
    let p_scalar_tup = taut_syntax::parse(
        "fn f(x Int, g Int) Int { match (g, 0) { (n, _) => n(x) + n } }",
    )
    .unwrap();
    let Item::Fn(fstup) = &p_scalar_tup.items[0] else { unreachable!() };
    let stup_nc = non_callable_idents_from_fn_decl(fstup);
    let stup_blk = substitute_block_idents_with_non_callable(&fstup.body, &map, &stup_nc);
    let ExprKind::Match { arms: starms, .. } = &stup_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    let Pattern::Tuple(stp, _) = &starms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(st_n, _) = &stp[0] else { unreachable!() };
    assert!(
        st_n != "n" && st_n.starts_with("__alpha_n_"),
        "R10 P0-3: scalar tuple pattern binder `n` MUST alpha-rename, got: {}",
        st_n
    );
    let ExprKind::Binary { left: st_call, right: st_val, .. } = &starms[0].body.kind else {
        unreachable!()
    };
    assert!(
        matches!(&st_call.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R10 P0-3: scalar tuple element `g: Int` MUST preserve free-function callee `n(n)`, got: {:?}",
        st_call.kind
    );
    assert!(
        matches!(&st_val.kind, ExprKind::Ident(v) if v == st_n),
        "R10 P0-3: value reference `n` MUST still rename to `{}`, got: {:?}",
        st_n,
        st_val.kind
    );

    // 10. Round-10 P0-3: Local scalar `let g = 0; match (g, 0) { (n, _) => n(x) }` also tracks
    //     non-callability internally across statements without external type info!
    let p_loc_scalar = taut_syntax::parse(
        "fn f(x Int) Int { let g = 0\n match (g, 0) { (n, _) => n(x) } }",
    )
    .unwrap();
    let Item::Fn(fls) = &p_loc_scalar.items[0] else { unreachable!() };
    let ls_blk = substitute_block_idents(&fls.body, &map);
    let ExprKind::Match { arms: ls_arms, .. } = &ls_blk.tail.as_deref().unwrap().kind else {
        unreachable!()
    };
    assert!(
        matches!(&ls_arms[0].body.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R10 P0-3: local scalar `let g = 0; match (g, 0)` MUST preserve free callee `n(n)`, got: {:?}",
        ls_arms[0].body.kind
    );

    // 11. Round-11 P0-3: Following replacement identifiers MUST preserve replacement-scope
    //     non-callability (`p -> g` with `g: Int` preserves free callee `n(n)`), while keeping
    //     cross-scope isolation (callee `g: Int` MUST NOT make caller's callable `g` non-callable)!
    let p_repl = taut_syntax::parse(
        "fn f(x Int, p Int) Int { match (p, 0) { (n, _) => n(x) + n } }",
    )
    .unwrap();
    let Item::Fn(frepl) = &p_repl.items[0] else { unreachable!() };
    let mut repl_map = map.clone();
    repl_map.insert(
        "p".to_string(),
        Expr {
            kind: ExprKind::Ident("g".to_string()),
            span: Span::default(),
            id: Default::default(),
        },
    );
    let expr_nc_no_p: BTreeSet<String> = ["x".to_string()].into_iter().collect();
    let caller_nc_g: BTreeSet<String> = ["g".to_string(), "n".to_string()].into_iter().collect();
    let sub_repl = substitute_expr_idents_with_non_callable_env(
        frepl.body.tail.as_deref().unwrap(),
        &repl_map,
        &expr_nc_no_p,
        &caller_nc_g,
    );
    let ExprKind::Match { arms: rarms, .. } = &sub_repl.kind else { unreachable!() };
    let Pattern::Tuple(rtp, _) = &rarms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(r_n, _) = &rtp[0] else { unreachable!() };
    let ExprKind::Binary { left: r_call, right: r_val, .. } = &rarms[0].body.kind else {
        unreachable!()
    };
    assert!(
        matches!(&r_call.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R11 P0-3: replacement `p -> g` with caller `g: Int` MUST preserve free callee `n(n)`, got: {:?}",
        r_call.kind
    );
    assert!(
        matches!(&r_val.kind, ExprKind::Ident(v) if v == r_n),
        "R11 P0-3: value ref `n` MUST rename to `{}`, got: {:?}",
        r_n,
        r_val.kind
    );
    // Cross-scope negative control: callee has scalar `g`, caller has callable `g` passed to generic `p`!
    let callee_nc_g: BTreeSet<String> = ["x".to_string(), "g".to_string()].into_iter().collect();
    let caller_nc_empty: BTreeSet<String> = BTreeSet::new();
    let sub_cross = substitute_expr_idents_with_non_callable_env(
        frepl.body.tail.as_deref().unwrap(),
        &repl_map,
        &callee_nc_g,
        &caller_nc_empty,
    );
    let ExprKind::Match { arms: carms, .. } = &sub_cross.kind else { unreachable!() };
    let Pattern::Tuple(ctp, _) = &carms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(c_n, _) = &ctp[0] else { unreachable!() };
    let ExprKind::Binary { left: c_call, .. } = &carms[0].body.kind else { unreachable!() };
    assert!(
        matches!(&c_call.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == c_n)
            && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
        "R11 P0-3: cross-scope caller callable `g` MUST NOT inherit callee scalar `g`, got: {:?}",
        c_call.kind
    );

    // 12. Round-11 P0-3: Record-update desugared block unwrapping MUST preserve non-callability
    //     of outer scalar `g: Int` (never fall back to empty non-callable set)!
    let p_rec = taut_syntax::parse(
        "record Boxed { a Int, b Int }\nfn f(n Boxed, g Int) Boxed { let tmp = n\n Boxed { a = tmp.a, b = match (g, 0) { (n, _) => n(tmp.a) + n } } }",
    )
    .unwrap();
    let ctx = CheckerCtx::new(&p_rec);
    let Item::Fn(frec) = &p_rec.items[1] else { unreachable!() };
    let mut vt_rec = BTreeMap::new();
    for p in &frec.params {
        vt_rec.insert(p.name.clone(), p.ty.clone());
    }
    let blk_expr_rec = Expr {
        kind: ExprKind::Block(frec.body.clone()),
        span: Span::default(),
        id: Default::default(),
    };
    let (_, fields) = ctx
        .unwrap_record_lit_or_update(&blk_expr_rec, &vt_rec)
        .expect("record-update block unwraps cleanly");
    let (_, b_expr) = fields.iter().find(|(k, _)| k == "b").unwrap();
    let ExprKind::Match { arms: barms, .. } = &b_expr.kind else { unreachable!() };
    let Pattern::Tuple(btp, _) = &barms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(b_n, _) = &btp[0] else { unreachable!() };
    let ExprKind::Binary { left: b_call, right: b_val, .. } = &barms[0].body.kind else {
        unreachable!()
    };
    assert!(
        matches!(&b_call.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Field { target, field }
                if matches!(&target.kind, ExprKind::Ident(t) if t == "n") && field == "a")),
        "R11 P0-3: record-update unwrap MUST preserve free callee `n(n.a)` when `g: Int`, got: {:?}",
        b_call.kind
    );
    assert!(
        matches!(&b_val.kind, ExprKind::Ident(v) if v == b_n),
        "R11 P0-3: value ref `n` in record-update field MUST rename to `{}`, got: {:?}",
        b_n,
        b_val.kind
    );

    // 13. Round-11 P0-3: `inline_simple_pure_tail` MUST record scalar local aliases (`let a: Int = ...; let b = a`)
    //     into `param_nc` so `match (b, 0) { (n, _) => n(x) + n }` preserves free callee `n`!
    let p_sum = taut_syntax::parse(
        "fn f(n Int) Int { let a Int = helper(n)\n let b = a\n match (b, 0) { (n, _) => n(a) + n } }",
    )
    .unwrap();
    let Item::Fn(fsum) = &p_sum.items[0] else { unreachable!() };
    let inlined = super::super::fn_check_pure_summary::inline_simple_pure_tail(fsum)
        .expect("simple pure tail inlines");
    let ExprKind::Match { arms: sarms, .. } = &inlined.kind else { unreachable!() };
    let Pattern::Tuple(stp2, _) = &sarms[0].patterns[0] else { unreachable!() };
    let Pattern::Ident(s_n, _) = &stp2[0] else { unreachable!() };
    let ExprKind::Binary { left: s_call, right: s_val, .. } = &sarms[0].body.kind else {
        unreachable!()
    };
    assert!(
        s_n != "n" && s_n.starts_with("__alpha_n_"),
        "R11 P0-3: pattern binder `n` in `inline_simple_pure_tail` MUST alpha-rename, got: {}",
        s_n
    );
    assert!(
        matches!(&s_call.kind, ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
            && matches!(&args[0].value.kind, ExprKind::Call { callee: inner_c, args: inner_a }
                if matches!(&inner_c.kind, ExprKind::Ident(ic) if ic == "helper")
                && matches!(&inner_a[0].value.kind, ExprKind::Ident(ia) if ia == "n"))),
        "R11 P0-3: scalar local alias chain in `inline_simple_pure_tail` MUST preserve free callee `n(helper(n))`, got: {:?}",
        s_call.kind
    );
    assert!(
        matches!(&s_val.kind, ExprKind::Ident(v) if v == s_n),
        "R11 P0-3: value ref `n` in `inline_simple_pure_tail` MUST rename to `{}`, got: {:?}",
        s_n,
        s_val.kind
    );

    // 14. Round-12 P0-2: End-to-end `exprs_type_check.rs` record-refinement `ExprKind::Call`
    //     postcondition path MUST pass caller `var_types` as `repl_non_callable`!
    //     Calling `mk(n(0), g)` substitutes `x -> n(0)` (forcing alpha-rename of local binder
    //     `n`) and `p -> g` (where `p: T` is generic, so `fdecl_nc` lacks `p`). When caller has
    //     `g: Int`, `{ let n = p; n(x) }` MUST preserve free pure callee `n(n(0))`
    //     (= `20 >= 10`) and prove `PosBox`; when `g: fn(Int) Int`, it MUST fail closed!
    let p_e2e = taut_syntax::parse(
        r#"
record Boxed {
    v Int,
}
alias PosBox = Boxed where self.v >= 10

pure fn n(z Int) Int { z + 10 }

fn mk[T](x Int, p T) Boxed
    ensures result.v == { let n = p
        n(x) }
{
    Boxed { v = n(x) }
}

fn caller(g Int) PosBox {
    mk(n(0), g)
}

fn caller_cb(g fn(Int) Int) PosBox {
    mk(n(0), g)
}
"#,
    )
    .unwrap();
    let Item::Fn(fcaller) = &p_e2e.items[4] else { unreachable!() };
    let Item::Fn(fcaller_cb) = &p_e2e.items[5] else { unreachable!() };
    let call_expr = fcaller.body.tail.as_deref().unwrap();
    let ret_ty = fcaller.ret_ty.as_ref().unwrap();
    let env_e2e = L0Env::default();
    let smt_vars_e2e: BTreeSet<String> = ["g".to_string()].into_iter().collect();
    let mut vt_scalar = BTreeMap::new();
    for p in &fcaller.params {
        vt_scalar.insert(p.name.clone(), p.ty.clone());
    }
    let mut ctx_ok = CheckerCtx::new(&p_e2e);
    ctx_ok.check_expr_satisfies_type(
        call_expr,
        ret_ty,
        &env_e2e,
        &smt_vars_e2e,
        &[],
        &vt_scalar,
        "return value of `caller`",
        call_expr.span,
    );
    assert!(
        ctx_ok.acc.diagnostics.is_empty()
            && ctx_ok.acc.proofs.iter().any(|pr| pr.obligation.contains("PosBox")),
        "R12 P0-2: record-refinement Call path with caller `g: Int` MUST preserve free `n(n(0))` and prove `PosBox`, got diagnostics={:?}, proofs={:?}",
        ctx_ok.acc.diagnostics,
        ctx_ok.acc.proofs
    );
    // Negative control: same call when caller's `g` is callable `fn(Int) Int` MUST fail closed!
    let mut vt_callable = BTreeMap::new();
    for p in &fcaller_cb.params {
        vt_callable.insert(p.name.clone(), p.ty.clone());
    }
    let mut ctx_neg = CheckerCtx::new(&p_e2e);
    ctx_neg.check_expr_satisfies_type(
        call_expr,
        ret_ty,
        &env_e2e,
        &smt_vars_e2e,
        &[],
        &vt_callable,
        "return value of `caller`",
        call_expr.span,
    );
    assert!(
        !ctx_neg.acc.diagnostics.is_empty(),
        "R12 P0-2: record-refinement Call path with callable `g: fn(Int) Int` MUST NOT conflate `g` with free `n` (must fail closed)"
    );
}

#[test]
fn r17_direct_unrenamed_checker_blocks_shadowed_for_range_and_adt_match() {
    // Directly invoke `CheckerCtx::check_block` WITHOUT `alpha_rename_body_with_init` using an
    // unconstrained `y: Int` in `assert { y == 0 }` (which L0 leaves `Unknown` -> sent to Z3!)
    // so ANY contradictory `x < x` in `body_premises` or cyclic `x == Nat.Succ(x)` in `arm_premises`
    // would make Z3 return `unsat` and falsely accept! Both MUST emit `E0434` (Z3 counterexample)!
    let prog = taut_syntax::parse(
        r#"
pub enum Nat {
    Zero
    Succ(Nat)
}
pub fn bad_for_direct(x Int, y Int) Int {
    for x in 0..x {
        assert { y == 0 }
    }
    0
}
pub fn bad_adt_direct(x Nat, y Int) Int {
    match x {
        Nat.Succ(x) => {
            assert { y == 0 }
            0
        }
        Nat.Zero => 0
    }
}
"#,
    )
    .expect("parse direct shadow test");

    let Item::Fn(f_for) = &prog.items[1] else {
        unreachable!()
    };
    let Item::Fn(f_adt) = &prog.items[2] else {
        unreachable!()
    };

    // 1. Direct unrenamed `for x in 0..x { assert { y == 0 } }`
    let mut ctx_for = CheckerCtx::new(&prog);
    let mut env_for = crate::l0::L0Env::default();
    env_for.int_kinds.insert("x".into(), taut_syntax::ScalarKind::I64);
    env_for.int_kinds.insert("y".into(), taut_syntax::ScalarKind::I64);
    let mut smt_for = BTreeSet::new();
    smt_for.insert("x".into());
    smt_for.insert("y".into());
    let mut prems_for = Vec::new();
    let mut vt_for = BTreeMap::new();
    for p in &f_for.params {
        vt_for.insert(p.name.clone(), p.ty.clone());
    }
    let mut mut_for = BTreeSet::new();
    let mut act_for = None;
    let mut saw_ret = false;
    ctx_for.check_block(
        &f_for.body,
        f_for,
        &mut env_for,
        &mut smt_for,
        &mut prems_for,
        &mut vt_for,
        &mut mut_for,
        &mut act_for,
        &mut saw_ret,
    );
    assert!(
        ctx_for
            .acc
            .diagnostics
            .iter()
            .any(|d| matches!(d.code.as_str(), "E0412" | "E0413" | "E0434")),
        "R17 direct unrenamed `for x in 0..x {{ assert {{ y == 0 }} }}` MUST reject via Z3 (no `x < x` vacuity), got: {:?}",
        ctx_for.acc.diagnostics
    );

    // 2. Direct unrenamed `match x { Nat.Succ(x) => { assert { y == 0 }; 0 }, Nat.Zero => 0 }`
    let mut ctx_adt = CheckerCtx::new(&prog);
    ctx_adt.fn_state.cur_adt_vars.insert("x".into(), "Nat".into());
    let mut env_adt = crate::l0::L0Env::default();
    env_adt.int_kinds.insert("y".into(), taut_syntax::ScalarKind::I64);
    let mut smt_adt = BTreeSet::new();
    smt_adt.insert("y".into());
    let mut prems_adt = Vec::new();
    let mut vt_adt = BTreeMap::new();
    for p in &f_adt.params {
        vt_adt.insert(p.name.clone(), p.ty.clone());
    }
    let mut mut_adt = BTreeSet::new();
    let mut act_adt = None;
    let mut saw_ret2 = false;
    ctx_adt.check_block(
        &f_adt.body,
        f_adt,
        &mut env_adt,
        &mut smt_adt,
        &mut prems_adt,
        &mut vt_adt,
        &mut mut_adt,
        &mut act_adt,
        &mut saw_ret2,
    );
    assert!(
        ctx_adt
            .acc
            .diagnostics
            .iter()
            .any(|d| matches!(d.code.as_str(), "E0412" | "E0413" | "E0434")),
        "R17 direct unrenamed `match x {{ Nat.Succ(x) => assert {{ y == 0 }} }}` MUST reject via Z3 (no cyclic `x == Succ(x)` vacuity), got: {:?}",
        ctx_adt.acc.diagnostics
    );
}

#[test]
fn r18_pure_summary_allocator_avoids_occupied_return_symbol_candidates() {
    // Directly exercises `CheckerCtx::verify_candidate_ensures_silent` when BOTH `"result"` and
    // `"__pure_summary_result_0"` are already occupied with narrower `UInt8` scalar kinds in `env`
    // and `smt_int_vars`, ensuring fresh `"__pure_summary_result_1"` is allocated instead and does
    // NOT unsoundly prove `result >= 0` for an unconstrained `Int` tail!
    let prog = taut_syntax::parse(
        r#"
pure fn id_int(x Int) Int { x }
"#,
    )
    .unwrap();
    let Item::Fn(fdecl) = &prog.items[0] else { unreachable!() };
    let tail_expr = fdecl.body.tail.as_deref().unwrap();

    let mut ctx = CheckerCtx::new(&prog);
    ctx.fn_state
        .cur_int_var_kinds
        .insert("result".into(), taut_syntax::ScalarKind::U8);
    ctx.fn_state
        .cur_int_var_kinds
        .insert("__pure_summary_result_0".into(), taut_syntax::ScalarKind::U8);
    ctx.fn_state
        .cur_int_var_kinds
        .insert("x".into(), taut_syntax::ScalarKind::I64);

    let mut env = crate::l0::L0Env::default();
    env.int_kinds.insert("result".into(), taut_syntax::ScalarKind::U8);
    env.int_kinds
        .insert("__pure_summary_result_0".into(), taut_syntax::ScalarKind::U8);
    env.int_kinds.insert("x".into(), taut_syntax::ScalarKind::I64);

    let mut smt_vars = BTreeSet::new();
    smt_vars.insert("result".into());
    smt_vars.insert("__pure_summary_result_0".into());
    smt_vars.insert("x".into());
    let smt_premises = Vec::new();

    let false_cand = taut_syntax::parse("fn c(result Int) Bool { result >= 0 }").unwrap();
    let Item::Fn(fc) = &false_cand.items[0] else { unreachable!() };
    let cand_ge0 = fc.body.tail.as_deref().unwrap();
    assert!(
        !ctx.verify_candidate_ensures_silent(
            fdecl,
            cand_ge0,
            tail_expr,
            &env,
            &smt_vars,
            &smt_premises,
        ),
        "R18 pure summary allocator MUST skip occupied `result`/`__pure_summary_result_0` (UInt8) and reject `result >= 0` for `x: Int`"
    );

    let true_cand = taut_syntax::parse("fn c(result Int, x Int) Bool { result == x }").unwrap();
    let Item::Fn(tc) = &true_cand.items[0] else { unreachable!() };
    let cand_eq_x = tc.body.tail.as_deref().unwrap();
    assert!(
        ctx.verify_candidate_ensures_silent(
            fdecl,
            cand_eq_x,
            tail_expr,
            &env,
            &smt_vars,
            &smt_premises,
        ),
        "R18 pure summary allocator MUST still prove valid `result == x` using fresh `__pure_summary_result_1`"
    );
}

#[test]
fn def185_verify_candidate_ensures_rejects_vacuous_premises() {
    let prog = taut_syntax::parse("pure fn inc(x Int) Int { x + 1 }\n").unwrap();
    let Item::Fn(fdecl) = &prog.items[0] else { unreachable!() };
    let tail_expr = fdecl.body.tail.as_deref().unwrap();
    let ctx = CheckerCtx::new(&prog);
    let env = crate::l0::L0Env::default();
    let mut smt_vars = BTreeSet::new();
    smt_vars.insert("x".into());

    let p1 = taut_syntax::parse("fn p(x Int) Bool { x > 10 }").unwrap();
    let p2 = taut_syntax::parse("fn p(x Int) Bool { x < 0 }").unwrap();
    let Item::Fn(fp1) = &p1.items[0] else { unreachable!() };
    let Item::Fn(fp2) = &p2.items[0] else { unreachable!() };
    let smt_premises = vec![
        (fp1.body.tail.as_deref().unwrap().clone(), BTreeMap::new()),
        (fp2.body.tail.as_deref().unwrap().clone(), BTreeMap::new()),
    ];

    let bogus_cand = taut_syntax::parse("fn c(result Int, x Int) Bool { result < x }").unwrap();
    let Item::Fn(bc) = &bogus_cand.items[0] else { unreachable!() };
    assert!(
        !ctx.verify_candidate_ensures_silent(
            fdecl,
            bc.body.tail.as_deref().unwrap(),
            tail_expr,
            &env,
            &smt_vars,
            &smt_premises,
        ),
        "DEF-185: vacuous contradictory premises must NEVER prove `result < x` in speculative summary inference"
    );
}
