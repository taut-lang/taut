use super::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        if self.peek().kind == TokenKind::Return {
            let sp = self.peek().span;
            return self.parse_return_expr(sp);
        }
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek().kind {
                TokenKind::Question => {
                    let qspan = self.bump().span;
                    let span = expr.span.merge(qspan);
                    expr = Expr {
                        kind: ExprKind::Try(Box::new(expr)),
                        span,
                        id: Default::default(),
                    };
                }
                TokenKind::QuestionQuestion => {
                    let qspan = self.peek().span;
                    let adjacent_next = self.tokens.get(self.pos + 1).and_then(|t| {
                        if t.span.start == qspan.end {
                            Some(&t.kind)
                        } else {
                            None
                        }
                    });
                    match adjacent_next {
                        Some(TokenKind::Dot)
                            if !matches!(
                                self.tokens.get(self.pos + 2).map(|n| &n.kind),
                                Some(TokenKind::Ident(s))
                                    if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                            ) =>
                        {
                            let (next_expr, stop) = self.parse_postfix_opt_chain_dot(expr)?;
                            expr = next_expr;
                            if stop {
                                break;
                            }
                        }
                        Some(TokenKind::LBracket) => {
                            let (next_expr, stop) = self.parse_postfix_opt_chain_bracket(expr)?;
                            expr = next_expr;
                            if stop {
                                break;
                            }
                        }
                        _ => {
                            // Binary null-coalescing `a ?? b`, `a ?? [1, 2]`, `a ?? .Idle`
                            break;
                        }
                    }
                }
                TokenKind::Bang if self.peek_ahead_non_nl(1).kind == TokenKind::LParen => {
                    if let Some(next_expr) = self.parse_postfix_macro(&expr)? {
                        expr = next_expr;
                        continue;
                    }
                    break;
                }
                TokenKind::Dot => {
                    let (next_expr, stop) = self.parse_postfix_dot(expr)?;
                    expr = next_expr;
                    if stop {
                        break;
                    }
                }
                TokenKind::LParen => {
                    expr = self.parse_postfix_call(expr)?;
                }
                TokenKind::LBracket => {
                    expr = self.parse_postfix_bracket(expr)?;
                }
                _ => {
                    // Allow fluent multiline `.method()` / `??.method()` / `??[idx]` chaining across newlines,
                    // EXCEPT when `.` is followed by a PascalCase identifier (target-typed enum shorthand
                    // like `foo()\n.Idle`, which MUST parse as a separate primary expression!).
                    let saved = self.pos;
                    self.skip_newlines();
                    let next_is_dot_chain = self.peek().kind == TokenKind::Dot
                        && !matches!(
                            &self.peek_ahead_non_nl(1).kind,
                            TokenKind::Ident(s)
                                if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                        );
                    let next_is_opt_chain = self.peek().kind == TokenKind::QuestionQuestion
                        && self.tokens.get(self.pos + 1).is_some_and(|t| {
                            t.span.start == self.peek().span.end
                                && match t.kind {
                                    TokenKind::LBracket => true,
                                    TokenKind::Dot => !matches!(
                                        self.tokens.get(self.pos + 2).map(|n| &n.kind),
                                        Some(TokenKind::Ident(s))
                                            if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                                    ),
                                    _ => false,
                                }
                        });
                    if next_is_dot_chain || next_is_opt_chain {
                        continue;
                    }
                    self.pos = saved;
                    break;
                }
            }
        }
        Ok(expr)
    }

    fn build_opt_chain_match(
        &self,
        scrutinee: Expr,
        oc_name: String,
        inner: Expr,
        span: Span,
    ) -> Expr {
        let inner_span = inner.span;
        let wrapped_body = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("__opt_chain_wrap".into()),
                    span: inner_span,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: inner,
                }],
            },
            span: inner_span,
            id: Default::default(),
        };
        Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "Some".into(),
                            binding: Some(oc_name),
                            span: inner_span,
                        }],
                        guard: None,
                        body: wrapped_body,
                        span: inner_span,
                    },
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "None".into(),
                            binding: None,
                            span,
                        }],
                        guard: None,
                        body: Expr {
                            kind: ExprKind::Ident("None".into()),
                            span,
                            id: Default::default(),
                        },
                        span,
                    },
                ],
            },
            span,
            id: Default::default(),
        }
    }

    /// Continues regular postfix chaining (`.field`, `.method()`, `[idx]`, `.as?(T)`, `.match(Pat)`,
    /// `.await`, `.type`) inside an optional-chaining `Some(__oc) => __opt_chain_wrap(...)` scope.
    /// Stops at `?` (outer `Try`), another `??.`/`??[` (next optional-chaining step), or any
    /// non-postfix boundary (including `\n.PascalCase` target-typed enum shorthand).
    #[inline(never)]
    fn parse_opt_chain_tail(&mut self, mut inner: Expr) -> Result<(Expr, bool), ParseError> {
        loop {
            match self.peek().kind {
                TokenKind::Dot => {
                    let (next_inner, stop) = self.parse_postfix_dot(inner)?;
                    inner = next_inner;
                    if stop {
                        return Ok((inner, true));
                    }
                }
                TokenKind::LParen => {
                    inner = self.parse_postfix_call(inner)?;
                }
                TokenKind::LBracket => {
                    inner = self.parse_postfix_bracket(inner)?;
                }
                _ => {
                    let saved = self.pos;
                    self.skip_newlines();
                    let next_is_dot_chain = self.peek().kind == TokenKind::Dot
                        && !matches!(
                            &self.peek_ahead_non_nl(1).kind,
                            TokenKind::Ident(s)
                                if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                        );
                    if next_is_dot_chain {
                        continue;
                    }
                    self.pos = saved;
                    break;
                }
            }
        }
        Ok((inner, false))
    }

    #[inline(never)]
    fn parse_postfix_opt_chain_dot(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        let _qspan = self.bump().span; // `??`
        let oc_name = self.fresh_synth_ident("__oc");
        let base = Expr {
            kind: ExprKind::Ident(oc_name.clone()),
            span: expr.span,
            id: Default::default(),
        };
        let (first, stop1) = self.parse_postfix_dot(base)?;
        if stop1 {
            let span = expr.span.merge(first.span);
            return Ok((self.build_opt_chain_match(expr, oc_name, first, span), true));
        }
        let (inner, stop2) = self.parse_opt_chain_tail(first)?;
        let span = expr.span.merge(inner.span);
        Ok((self.build_opt_chain_match(expr, oc_name, inner, span), stop2))
    }

    #[inline(never)]
    fn parse_postfix_opt_chain_bracket(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        let _qspan = self.bump().span; // `??`
        let oc_name = self.fresh_synth_ident("__oc");
        let base = Expr {
            kind: ExprKind::Ident(oc_name.clone()),
            span: expr.span,
            id: Default::default(),
        };
        let first = self.parse_bracket_index_or_slice(base)?;
        let (inner, stop) = self.parse_opt_chain_tail(first)?;
        let span = expr.span.merge(inner.span);
        Ok((self.build_opt_chain_match(expr, oc_name, inner, span), stop))
    }

    #[inline(never)]
    fn parse_postfix_macro(&mut self, expr: &Expr) -> Result<Option<Expr>, ParseError> {
        let Some(mname) = expr_to_dotted_name(expr) else {
            return Ok(None);
        };
        self.bump(); // `!`
        self.bump(); // `(`
        self.paren_depth += 1;
        let mut args = Vec::new();
        let end_res: Result<Span, ParseError> = (|| loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                break Ok(self.bump().span);
            }
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break Ok(self.expect(TokenKind::RParen)?.span);
            }
        })();
        self.paren_depth -= 1;
        let end = end_res?;
        let span = expr.span.merge(end);
        Ok(Some(Expr {
            kind: ExprKind::MacroCall { name: mname, args },
            span,
            id: Default::default(),
        }))
    }

    #[inline(never)]
    fn parse_postfix_dot(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        let dot_span = self.bump().span;
        if matches!(
            self.peek().kind,
            TokenKind::Await | TokenKind::As | TokenKind::Match | TokenKind::Type
        ) || (matches!(&self.peek().kind, TokenKind::Ident(s) if s == "wrapping_as")
            && self.peek_ahead_non_nl(1).kind == TokenKind::LParen)
        {
            return self.parse_postfix_dot_special(expr);
        }
        if let TokenKind::Int(idx) = self.peek().kind {
            let ispan = self.bump().span;
            let span = expr.span.merge(ispan);
            return Ok((
                Expr {
                    kind: ExprKind::TupleIndex {
                        target: Box::new(expr),
                        index: idx.max(0) as usize,
                    },
                    span,
                    id: Default::default(),
                },
                false,
            ));
        }
        if self.recover
            && !matches!(self.peek().kind, TokenKind::Ident(_) | TokenKind::Union)
        {
            self.errors.push(ParseError {
                message: format!(
                    "expected identifier after `.`, found {:?}",
                    self.peek().kind
                ),
                span: dot_span,
            });
            let span = expr.span.merge(dot_span);
            return Ok((
                Expr {
                    kind: ExprKind::Field {
                        target: Box::new(expr),
                        field: String::new(),
                    },
                    span,
                    id: Default::default(),
                },
                true,
            ));
        }
        let (field, fspan) = if self.peek().kind == TokenKind::Union {
            ("union".to_string(), self.bump().span)
        } else {
            self.expect_ident()?
        };
        let span = expr.span.merge(fspan);
        // Qualified record literal: `subpkg.Point { x = 1, y = 2 }`
        let is_upper = field.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        if !self.no_struct_lit && is_upper && self.peek().kind == TokenKind::LBrace {
            if let Some(prefix) = expr_to_dotted_name(&expr) {
                let full_name = format!("{}.{}", prefix, field);
                self.bump(); // `{`
                let mut fields = Vec::new();
                let mut spread: Option<Box<Expr>> = None;
                let end = loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBrace {
                        break self.bump().span;
                    }
                    if self.peek().kind == TokenKind::DotDot {
                        let dd_span = self.bump().span;
                        if spread.is_some() {
                            return Err(ParseError {
                                message: "duplicate `..` base in record update expression".into(),
                                span: dd_span,
                            });
                        }
                        spread = Some(Box::new(self.parse_expr()?));
                        self.eat_sep();
                        continue;
                    }
                    let (fname, fspan) = self.expect_ident()?;
                    let fval = if self.peek().kind == TokenKind::Eq {
                        self.bump();
                        self.parse_expr()?
                    } else if matches!(
                        self.peek().kind,
                        TokenKind::Comma
                            | TokenKind::RBrace
                            | TokenKind::Semi
                            | TokenKind::Newline
                    ) {
                        Expr {
                            kind: ExprKind::Ident(fname.clone()),
                            span: fspan,
                            id: Default::default(),
                        }
                    } else {
                        self.expect(TokenKind::Eq)?;
                        unreachable!()
                    };
                    fields.push((fname, fval));
                    self.eat_sep();
                };
                return Ok((
                    Expr {
                        kind: if let Some(base) = spread {
                            ExprKind::RecordUpdate {
                                name: full_name,
                                version: None,
                                base,
                                fields,
                            }
                        } else {
                            ExprKind::RecordLit {
                                name: full_name,
                                version: None,
                                fields,
                            }
                        },
                        span: expr.span.merge(end),
                        id: Default::default(),
                    },
                    false,
                ));
            }
        }
        // Explicit Float-to-Int rounding/truncation methods:
        // `x.trunc_as?(Int)`, `x.round_as?(Int)`, `x.floor_as?(Int)`, `x.ceil_as?(Int)`
        if matches!(field.as_str(), "trunc_as" | "round_as" | "floor_as" | "ceil_as")
            && self.peek().kind == TokenKind::Question
            && self.peek_ahead_non_nl(1).kind == TokenKind::LParen
        {
            self.bump(); // `?`
            self.bump(); // `(`
            let saved_in_ret = self.in_fn_ret_ty;
            self.in_fn_ret_ty = false;
            let target_ty = self.parse_type_expr()?;
            self.in_fn_ret_ty = saved_in_ret;
            let end = self.expect(TokenKind::RParen)?.span;
            let full_span = expr.span.merge(end);
            return Ok((
                self.desugar_float_round_as_opt(expr, &field, target_ty, full_span)?,
                false,
            ));
        }
        Ok((
            Expr {
                kind: ExprKind::Field {
                    target: Box::new(expr),
                    field,
                },
                span,
                id: Default::default(),
            },
            false,
        ))
    }

    #[inline(never)]
    fn parse_postfix_dot_special(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        match self.peek().kind {
            TokenKind::Await => {
                let aspan = self.bump().span;
                let span = expr.span.merge(aspan);
                Ok((Expr { kind: ExprKind::Await(Box::new(expr)), span, id: Default::default() }, false))
            }
            TokenKind::As => self.parse_postfix_as_cast(expr),
            TokenKind::Match => self.parse_postfix_match(expr),
            TokenKind::Type => {
                let tspan = self.bump().span;
                let span = expr.span.merge(tspan);
                Ok((
                    Expr {
                        kind: ExprKind::Field { target: Box::new(expr), field: "type".into() },
                        span,
                        id: Default::default(),
                    },
                    false,
                ))
            }
            _ => self.parse_postfix_wrapping_as(expr),
        }
    }

    #[inline(never)]
    fn parse_postfix_wrapping_as(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        self.bump(); // `wrapping_as`
        self.bump(); // `(`
        self.paren_depth += 1;
        let ty_end_res = (|| -> Result<(TypeExpr, Span), ParseError> {
            self.skip_newlines();
            let ty = self.parse_type_expr()?;
            self.skip_newlines();
            let end = self.expect(TokenKind::RParen)?.span;
            Ok((ty, end))
        })();
        self.paren_depth -= 1;
        let (ty, end) = ty_end_res?;
        let span = expr.span.merge(end);
        Ok((
            Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(expr),
                    ty,
                    mode: CastMode::Wrapping,
                },
                span,
                id: Default::default(),
            },
            false,
        ))
    }

    #[inline(never)]
    fn parse_postfix_as_cast(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        let as_span = self.bump().span; // `as`
        let is_try = self.eat(&TokenKind::Question);
        let is_bang = !is_try && self.eat(&TokenKind::Bang);
        if self.peek().kind != TokenKind::LParen {
            return Err(ParseError {
                message: format!(
                    "expected `(Type)` after `.as{}`, found {:?}",
                    if is_try { "?" } else if is_bang { "!" } else { "" },
                    self.peek().kind
                ),
                span: as_span.merge(self.peek().span),
            });
        }
        self.bump(); // `(`
        self.paren_depth += 1;
        let ty_end_res = (|| -> Result<(TypeExpr, Span), ParseError> {
            self.skip_newlines();
            let ty = self.parse_type_expr()?;
            self.skip_newlines();
            let end = self.expect(TokenKind::RParen)?.span;
            Ok((ty, end))
        })();
        self.paren_depth -= 1;
        let (ty, end) = ty_end_res?;
        let span = expr.span.merge(end);
        let kind = if is_try {
            ExprKind::TryCast {
                expr: Box::new(expr),
                ty,
            }
        } else if is_bang {
            ExprKind::Cast {
                expr: Box::new(expr),
                ty,
                mode: CastMode::CheckedTrap,
            }
        } else {
            ExprKind::Cast {
                expr: Box::new(expr),
                ty,
                mode: CastMode::Proved,
            }
        };
        Ok((
            Expr {
                kind,
                span,
                id: Default::default(),
            },
            false,
        ))
    }

    #[inline(never)]
    fn parse_postfix_match(&mut self, expr: Expr) -> Result<(Expr, bool), ParseError> {
        let mspan = self.bump().span; // `match`
        if self.peek().kind == TokenKind::LParen {
            self.bump(); // `(`
            let saved_no_struct = self.no_struct_lit;
            self.no_struct_lit = false;
            self.paren_depth += 1;
            let pats_end_res = (|| -> Result<(Vec<Pattern>, Span), ParseError> {
                self.skip_newlines();
                let mut patterns = vec![self.parse_pattern()?];
                while self.eat_nl_before_binop(|k| *k == TokenKind::Pipe) {
                    self.bump();
                    self.skip_newlines();
                    patterns.push(self.parse_pattern()?);
                }
                self.skip_newlines();
                let end = self.expect(TokenKind::RParen)?.span;
                Ok((patterns, end))
            })();
            self.paren_depth -= 1;
            self.no_struct_lit = saved_no_struct;
            let (patterns, end) = pats_end_res?;
            let span = expr.span.merge(end);
            return Ok((
                Expr {
                    kind: ExprKind::MatchPred {
                        scrutinee: Box::new(expr),
                        patterns,
                    },
                    span,
                    id: Default::default(),
                },
                false,
            ));
        }
        if self.peek().kind == TokenKind::LBrace {
            self.bump(); // `{`
            let saved_no_struct = self.no_struct_lit;
            self.no_struct_lit = false;
            let arms_res = self.parse_match_arm_list();
            self.no_struct_lit = saved_no_struct;
            let (arms, end) = arms_res?;
            let span = expr.span.merge(end);
            return Ok((
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(expr),
                        arms,
                    },
                    span,
                    id: Default::default(),
                },
                false,
            ));
        }
        Err(ParseError {
            message: format!(
                "expected `(Pattern)` or `{{ arms... }}` after `.match`, found {:?}",
                self.peek().kind
            ),
            span: mspan.merge(self.peek().span),
        })
    }

    #[inline(never)]
    fn parse_postfix_call(&mut self, expr: Expr) -> Result<Expr, ParseError> {
        self.bump();
        let saved_no_struct = self.no_struct_lit;
        self.no_struct_lit = false;
        self.paren_depth += 1;
        let mut args = Vec::new();
        let end_res: Result<Span, ParseError> = (|| loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                break Ok(self.bump().span);
            }
            let is_named = matches!(self.peek().kind, TokenKind::Ident(_))
                && self.peek_ahead_non_nl(1).kind == TokenKind::Eq;
            if is_named {
                let (k, _) = self.expect_ident()?;
                self.expect(TokenKind::Eq)?;
                let v = self.parse_expr()?;
                args.push(CallArg {
                    name: Some(k),
                    value: v,
                });
            } else {
                let v = self.parse_expr()?;
                args.push(CallArg {
                    name: None,
                    value: v,
                });
            }
            if !self.eat(&TokenKind::Comma) {
                break Ok(self.expect(TokenKind::RParen)?.span);
            }
        })();
        self.paren_depth -= 1;
        self.no_struct_lit = saved_no_struct;
        let end = end_res?;
        let span = expr.span.merge(end);
        Ok(Expr {
            kind: ExprKind::Call {
                callee: Box::new(expr),
                args,
            },
            span,
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_postfix_bracket(&mut self, expr: Expr) -> Result<Expr, ParseError> {
        // Disambiguate generic call instantiation `decode[Order](raw)` vs indexing `arr[i]`
        // by speculatively parsing `[TypeExpr, ...]` ONLY when immediately followed by `(`.
        let saved = self.pos;
        self.bump();
        let mut parsed_type_args = Vec::new();
        let mut ok_generic = false;
        let mut generic_end = expr.span;
        if self.peek().kind != TokenKind::RBracket {
            let mut valid = true;
            loop {
                match self.parse_type_expr() {
                    Ok(t) => parsed_type_args.push(t),
                    Err(_) => {
                        valid = false;
                        break;
                    }
                }
                if !self.eat(&TokenKind::Comma) {
                    if self.peek().kind == TokenKind::RBracket {
                        generic_end = self.bump().span;
                    } else {
                        valid = false;
                    }
                    break;
                }
            }
            let is_type_head = matches!(
                &expr.kind,
                ExprKind::Ident(s) if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            ) || matches!(
                &expr.kind,
                ExprKind::Field { field, .. } if field.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            );
            let is_all_caps_head = matches!(
                &expr.kind,
                ExprKind::Ident(s)
                    if s.len() >= 2
                        && s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                        && s.chars().all(|c| !c.is_ascii_lowercase())
            );
            let next_dot_is_value_postfix = self.peek().kind == TokenKind::Dot
                && match &self.peek_ahead_non_nl(1).kind {
                    TokenKind::As | TokenKind::Await | TokenKind::Match => true,
                    TokenKind::Ident(m) => m == "wrapping_as",
                    _ => false,
                };
            let has_lowercase_type_arg = parsed_type_args.iter().any(|t| {
                matches!(
                    t,
                    TypeExpr::Named { name, args, .. }
                        if args.is_empty()
                            && name
                                .rsplit('.')
                                .next()
                                .is_some_and(|leaf| leaf.chars().next().is_some_and(|c| c.is_ascii_lowercase()))
                )
            });
            let is_all_caps_const_index = is_all_caps_head
                && parsed_type_args.iter().all(|t| {
                    matches!(
                        t,
                        TypeExpr::Named { name, args, .. }
                            if args.is_empty()
                                && !name.is_empty()
                                && name.bytes().all(|b| b.is_ascii_digit())
                    )
                });
            if valid
                && (self.peek().kind == TokenKind::LParen
                    || (is_type_head
                        && self.peek().kind == TokenKind::Dot
                        && !next_dot_is_value_postfix
                        && !has_lowercase_type_arg
                        && !is_all_caps_const_index))
            {
                ok_generic = true;
            }
        }
        if ok_generic {
            let span = expr.span.merge(generic_end);
            Ok(Expr {
                kind: ExprKind::GenericInst {
                    expr: Box::new(expr),
                    type_args: parsed_type_args,
                },
                span,
                id: Default::default(),
            })
        } else {
            self.pos = saved;
            self.parse_bracket_index_or_slice(expr)
        }
    }

    #[inline(never)]
    pub(super) fn parse_bracket_index_or_slice(&mut self, expr: Expr) -> Result<Expr, ParseError> {
        self.bump(); // `[`
        let mut open_end = false;
        let mut start_opt: Option<Expr> = None;
        let mut end_opt: Option<Expr> = None;
        let mut plain_idx: Option<Expr> = None;
        if self.peek().kind == TokenKind::DotDot {
            self.bump();
            if self.peek().kind == TokenKind::RBracket {
                open_end = true;
            } else {
                end_opt = Some(self.parse_coalesce()?);
            }
        } else if self.peek().kind == TokenKind::DotDotEq {
            self.bump();
            let r = self.parse_coalesce()?;
            let rspan = r.span;
            end_opt = Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(r),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(1),
                        span: rspan,
                     id: Default::default() }),
                },
                span: rspan,
             id: Default::default() });
        } else {
            let first = self.parse_coalesce()?;
            if self.peek().kind == TokenKind::DotDot {
                self.bump();
                start_opt = Some(first);
                if self.peek().kind == TokenKind::RBracket {
                    open_end = true;
                } else {
                    end_opt = Some(self.parse_coalesce()?);
                }
            } else if self.peek().kind == TokenKind::DotDotEq {
                self.bump();
                let r = self.parse_coalesce()?;
                let rspan = r.span;
                start_opt = Some(first);
                end_opt = Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(r),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(1),
                            span: rspan,
                         id: Default::default() }),
                    },
                    span: rspan,
                 id: Default::default() });
            } else {
                plain_idx = Some(first);
            }
        }
        let end = self.expect(TokenKind::RBracket)?.span;
        let span = expr.span.merge(end);
        if let Some(idx) = plain_idx {
            Ok(Expr {
                kind: ExprKind::Index {
                    target: Box::new(expr),
                    index: Box::new(idx),
                },
                span,
             id: Default::default() })
        } else if !open_end {
            let lo = start_opt.unwrap_or(Expr {
                kind: ExprKind::Int(0),
                span,
             id: Default::default() });
            let hi = end_opt.unwrap();
            let rspan = lo.span.merge(hi.span);
            Ok(Expr {
                kind: ExprKind::Index {
                    target: Box::new(expr),
                    index: Box::new(Expr {
                        kind: ExprKind::Range {
                            start: Box::new(lo),
                            end: Box::new(hi),
                        },
                        span: rspan,
                     id: Default::default() }),
                },
                span,
             id: Default::default() })
        } else {
            let lo = start_opt.unwrap_or(Expr {
                kind: ExprKind::Int(0),
                span,
             id: Default::default() });
            if Self::is_pure_place_expr(&expr) {
                let hi = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("len".into()),
                            span,
                         id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: expr.clone(),
                        }],
                    },
                    span,
                 id: Default::default() };
                Ok(Expr {
                    kind: ExprKind::Index {
                        target: Box::new(expr),
                        index: Box::new(Expr {
                            kind: ExprKind::Range {
                                start: Box::new(lo),
                                end: Box::new(hi),
                            },
                            span,
                         id: Default::default() }),
                    },
                    span,
                 id: Default::default() })
            } else {
                let tmp = self.fresh_synth_ident("__sl_t");
                let tmp_ident = Expr {
                    kind: ExprKind::Ident(tmp.clone()),
                    span,
                 id: Default::default() };
                let hi = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("len".into()),
                            span,
                         id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: tmp_ident.clone(),
                        }],
                    },
                    span,
                 id: Default::default() };
                Ok(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: tmp,
                            ty: None,
                            value: expr,
                            is_mut: false,
                            span,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Index {
                                target: Box::new(tmp_ident),
                                index: Box::new(Expr {
                                    kind: ExprKind::Range {
                                        start: Box::new(lo),
                                        end: Box::new(hi),
                                    },
                                    span,
                                 id: Default::default() }),
                            },
                            span,
                         id: Default::default() })),
                        span,
                    }),
                    span,
                 id: Default::default() })
            }
        }
    }
}
