use super::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_block(&mut self) -> Result<Block, ParseError> {
        self.enter_parse_depth()?;
        let res = self.parse_block_inner();
        self.leave_parse_depth();
        res
    }

    #[inline(never)]
    fn parse_ghost_or_proof_stmt(&mut self) -> Result<Stmt, ParseError> {
        if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ghost") {
            let start = self.bump().span;
            self.skip_newlines();
            if self.peek().kind != TokenKind::LBrace {
                return Err(ParseError {
                    message: "single-statement `ghost let` / `ghost assert` is deprecated; use a `ghost { ... }` block".into(),
                    span: start,
                });
            }
            let body = self.parse_block()?;
            let span = start.merge(body.span);
            return Ok(Stmt::Ghost {
                body,
                proof_steps: None,
                span,
            });
        }
        let start = self.bump().span;
        self.skip_newlines();
        let (steps, end_span) = self.parse_proof_tactic_block()?;
        let span = start.merge(end_span);
        Ok(Stmt::Ghost {
            body: Block {
                stmts: Vec::new(),
                tail: None,
                span,
            },
            proof_steps: Some(steps),
            span,
        })
    }

    #[inline(never)]
    fn parse_assign_after_lhs(&mut self, expr: Expr) -> Result<Stmt, ParseError> {
        let op = match self.bump().kind {
            TokenKind::Eq => AssignOp::Set,
            TokenKind::PlusEq => AssignOp::AddSet,
            TokenKind::MinusEq => AssignOp::SubSet,
            TokenKind::StarEq => AssignOp::MulSet,
            TokenKind::SlashEq => AssignOp::DivSet,
            TokenKind::AmpEq => AssignOp::BitAndSet,
            TokenKind::PipeEq => AssignOp::BitOrSet,
            TokenKind::CaretEq => AssignOp::BitXorSet,
            TokenKind::ShlEq => AssignOp::ShlSet,
            TokenKind::ShrEq => AssignOp::ShrSet,
            _ => unreachable!(),
        };
        let value = self.parse_expr()?;
        let span = expr.span.merge(value.span);
        if op == AssignOp::Set && matches!(&expr.kind, ExprKind::Ident(s) if s == "_") {
            return Err(ParseError {
                message: "standalone `_ = <expr>` is deprecated; use `discard <expr>` instead".into(),
                span,
            });
        }
        Ok(Stmt::Assign {
            target: expr,
            op,
            value,
            span,
            id: Default::default(),
        })
    }

    fn parse_block_inner(&mut self) -> Result<Block, ParseError> {
        let start = self.expect(TokenKind::LBrace)?.span;
        let mut stmts = Vec::new();
        let mut tail = None;
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok(Block {
                    stmts,
                    tail,
                    span: start.merge(end),
                });
            }
            if self.recover && self.peek().kind == TokenKind::Eof {
                let end = self.peek().span;
                self.errors.push(ParseError {
                    message: "unclosed block `{`: reached end of file".into(),
                    span: end,
                });
                return Ok(Block {
                    stmts,
                    tail,
                    span: start.merge(end),
                });
            }
            if (matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ghost")
                && matches!(
                    self.peek_ahead_non_nl(1).kind,
                    TokenKind::LBrace | TokenKind::Let | TokenKind::Assert
                ))
                || (matches!(&self.peek().kind, TokenKind::Ident(s) if s == "proof" || s == "by")
                    && self.peek_ahead_non_nl(1).kind == TokenKind::LBrace)
            {
                stmts.push(self.parse_ghost_or_proof_stmt()?);
                self.eat_sep();
                continue;
            }
            if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "mutate")
                && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_))
                && self.peek_ahead_non_nl(2).kind == TokenKind::LBrace
            {
                let sp = self.peek().span.merge(self.peek_ahead_non_nl(2).span);
                return Err(ParseError {
                    message: "`mutate x { ... }` blocks have been retired (D-65); mutate record fields directly — `where` invariants are verified automatically on scope exit, early return, and escape".into(),
                    span: sp,
                });
            }
            if self.peek().kind == TokenKind::Let || self.peek().kind == TokenKind::Var {
                if self.try_parse_let_record_destructure(&mut stmts)? {
                    self.eat_sep();
                    continue;
                }
            }
            if self.is_discard_stmt_start()
                || self.is_phase_stmt_start()
                || (matches!(self.peek().kind, TokenKind::Label(_))
                    && self.peek_ahead_non_nl(1).kind == TokenKind::Colon
                    && matches!(self.peek_ahead_non_nl(2).kind, TokenKind::While | TokenKind::For))
                || matches!(
                    self.peek().kind,
                    TokenKind::Let
                        | TokenKind::Var
                        | TokenKind::Return
                        | TokenKind::Assert
                        | TokenKind::While
                        | TokenKind::For
                        | TokenKind::Break
                        | TokenKind::Continue
                        | TokenKind::Defer
                )
            {
                match self.parse_stmt() {
                    Ok(st) => {
                        stmts.push(st);
                        self.eat_sep();
                    }
                    Err(e) if self.recover => {
                        self.errors.push(e);
                        self.sync_to_stmt_end();
                    }
                    Err(e) => return Err(e),
                }
                continue;
            }
            let expr = match self.parse_expr() {
                Ok(e) => e,
                Err(e) if self.recover => {
                    self.errors.push(e);
                    self.sync_to_stmt_end();
                    continue;
                }
                Err(e) => return Err(e),
            };
            if matches!(
                self.peek().kind,
                TokenKind::Eq
                    | TokenKind::PlusEq
                    | TokenKind::MinusEq
                    | TokenKind::StarEq
                    | TokenKind::SlashEq
                    | TokenKind::AmpEq
                    | TokenKind::PipeEq
                    | TokenKind::CaretEq
                    | TokenKind::ShlEq
                    | TokenKind::ShrEq
            ) {
                stmts.push(self.parse_assign_after_lhs(expr)?);
                self.eat_sep();
                continue;
            }
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                tail = Some(Box::new(expr));
            } else {
                let span = expr.span;
                stmts.push(Stmt::Expr { expr, is_discard: false, span });
                let _ = self.eat(&TokenKind::Semi);
            }
        }
    }

    #[inline(never)]
    pub(super) fn try_parse_let_record_destructure(&mut self, out: &mut Vec<Stmt>) -> Result<bool, ParseError> {
        let saved = self.pos;
        let start = self.peek().span;
        let is_mut = self.bump().kind == TokenKind::Var;
        let mut type_name = match &self.peek().kind {
            TokenKind::Ident(s) => s.clone(),
            _ => {
                self.pos = saved;
                return Ok(false);
            }
        };
        let mut type_end = self.bump().span;
        while self.peek().kind == TokenKind::Dot {
            if let TokenKind::Ident(seg) = &self.tokens[(self.pos + 1).min(self.tokens.len() - 1)].kind {
                let seg = seg.clone();
                self.bump(); // `.`
                type_end = self.bump().span;
                type_name.push('.');
                type_name.push_str(&seg);
            } else {
                self.pos = saved;
                return Ok(false);
            }
        }
        let last_seg = type_name.rsplit('.').next().unwrap_or("");
        if !last_seg.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
            self.pos = saved;
            return Ok(false);
        }
        let mut type_args = Vec::new();
        if self.peek().kind == TokenKind::LBracket {
            self.bump();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBracket {
                    type_end = self.bump().span;
                    break;
                }
                match self.parse_type_expr() {
                    Ok(t) => type_args.push(t),
                    Err(_) => {
                        self.pos = saved;
                        return Ok(false);
                    }
                }
                if !self.eat(&TokenKind::Comma) {
                    if self.peek().kind == TokenKind::RBracket {
                        type_end = self.bump().span;
                        break;
                    }
                    self.pos = saved;
                    return Ok(false);
                }
            }
        }
        if self.peek().kind != TokenKind::LBrace {
            self.pos = saved;
            return Ok(false);
        }
        // Unambiguously a record destructuring pattern: `let [mod.]Record[T] { f1, f2 = alias, .. } = expr`
        self.bump(); // `{`
        let mut bindings: Vec<(String, String, Span)> = Vec::new();
        let mut has_rest = false;
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                self.bump();
                break;
            }
            if self.peek().kind == TokenKind::DotDot {
                has_rest = true;
                self.bump();
                self.skip_newlines();
                let _ = self.eat(&TokenKind::Comma);
                self.skip_newlines();
                self.expect(TokenKind::RBrace)?;
                break;
            }
            let (fname, fspan) = self.expect_ident()?;
            let (bname, bspan) = if self.eat(&TokenKind::Eq) {
                match self.expect_ident() {
                    Ok(pair) => pair,
                    Err(_) => {
                        // Refutable record pattern (e.g. `let Pair { a = 0, b } = p else { ... }`)
                        self.pos = saved;
                        return Ok(false);
                    }
                }
            } else {
                (fname.clone(), fspan)
            };
            bindings.push((fname, bname, fspan.merge(bspan)));
            self.skip_newlines();
            if !self.eat(&TokenKind::Comma) {
                self.skip_newlines();
                self.expect(TokenKind::RBrace)?;
                break;
            }
        }
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        if self.peek_non_nl().kind == TokenKind::Else {
            self.pos = saved;
            return Ok(false);
        }
        let full_span = start.merge(value.span);
        let rec_ty = TypeExpr::Named {
            name: type_name,
            args: type_args,
            version: None,
            span: start.merge(type_end),
        };
        out.push(Stmt::LetRecord {
            ty: rec_ty,
            fields: bindings,
            has_rest,
            value,
            is_mut,
            span: full_span,
        });
        Ok(true)
    }

    pub(super) fn is_discard_stmt_start(&self) -> bool {
        if !matches!(&self.peek().kind, TokenKind::Ident(s) if s == "discard") {
            return false;
        }
        let next_kind = &self.tokens[(self.pos + 1).min(self.tokens.len() - 1)].kind;
        matches!(
            next_kind,
            TokenKind::Ident(_)
                | TokenKind::Int(_)
                | TokenKind::Float(_)
                | TokenKind::Str(_)
                | TokenKind::FStr(_)
                | TokenKind::True
                | TokenKind::False
                | TokenKind::If
                | TokenKind::Match
                | TokenKind::Unsafe
                | TokenKind::Comptime
                | TokenKind::Await
                | TokenKind::LBrace
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::Minus
                | TokenKind::Bang
                | TokenKind::Tilde
        )
    }

    pub(super) fn is_phase_stmt_start(&self) -> bool {
        if !matches!(&self.peek().kind, TokenKind::Ident(s) if s == "phase") {
            return false;
        }
        let Some(t1) = self.tokens.get(self.pos + 1) else {
            return false;
        };
        if t1.kind == TokenKind::LParen {
            let Some(t2) = self.tokens.get(self.pos + 2) else {
                return false;
            };
            let Some(t3) = self.tokens.get(self.pos + 3) else {
                return false;
            };
            if matches!(t2.kind, TokenKind::Ident(_)) && t3.kind == TokenKind::RParen {
                let mut p = self.pos + 4;
                while p < self.tokens.len() && self.tokens[p].kind == TokenKind::Newline {
                    p += 1;
                }
                return self
                    .tokens
                    .get(p)
                    .is_some_and(|t| t.kind == TokenKind::LBrace);
            }
            return false;
        }
        if matches!(t1.kind, TokenKind::Ident(_)) {
            let mut p = self.pos + 2;
            while p < self.tokens.len() && self.tokens[p].kind == TokenKind::Newline {
                p += 1;
            }
            return self
                .tokens
                .get(p)
                .is_some_and(|t| t.kind == TokenKind::LBrace);
        }
        false
    }

    pub(super) fn parse_stmt(&mut self) -> Result<Stmt, ParseError> {
        self.skip_newlines();
        if self.is_discard_stmt_start() {
            let start = self.bump().span;
            let expr = self.parse_expr()?;
            let span = start.merge(expr.span);
            return Ok(Stmt::Expr {
                expr,
                is_discard: true,
                span,
            });
        }
        if self.is_phase_stmt_start() {
            let start = self.bump().span;
            let target = if self.eat(&TokenKind::LParen) {
                let (t, _) = self.expect_ident()?;
                self.expect(TokenKind::RParen)?;
                t
            } else {
                let (t, _) = self.expect_ident()?;
                t
            };
            self.skip_newlines();
            let body = self.parse_block()?;
            let span = start.merge(body.span);
            return Ok(Stmt::Phase { target, body, span });
        }
        match self.peek().kind {
            TokenKind::Let | TokenKind::Var => {
                let start = self.peek().span;
                let is_mut = self.bump().kind == TokenKind::Var;
                let after_kw = self.pos;
                let is_refutable_start = match &self.peek().kind {
                    TokenKind::Int(_)
                    | TokenKind::Str(_)
                    | TokenKind::True
                    | TokenKind::False
                    | TokenKind::Minus
                    | TokenKind::Dot => true,
                    TokenKind::Ident(s) => {
                        let is_upper = s.chars().next().is_some_and(|c| c.is_ascii_uppercase());
                        let next_kind = &self.peek_ahead_non_nl(1).kind;
                        *next_kind == TokenKind::Dot
                            || (is_upper
                                && matches!(next_kind, TokenKind::LParen | TokenKind::LBrace))
                    }
                    _ => false,
                };
                if is_refutable_start {
                    return self.parse_let_else(start, is_mut);
                }
                if self.peek().kind == TokenKind::LParen {
                    let tuple_try: Result<Stmt, ParseError> = (|| {
                        self.bump();
                        let mut names = Vec::new();
                        loop {
                            self.skip_newlines();
                            if self.peek().kind == TokenKind::RParen {
                                self.bump();
                                break;
                            }
                            let (n, _) = self.expect_ident()?;
                            names.push(n);
                            if !self.eat(&TokenKind::Comma) {
                                self.expect(TokenKind::RParen)?;
                                break;
                            }
                        }
                        let ty = if self.peek().kind != TokenKind::Eq {
                            Some(self.parse_type_expr()?)
                        } else {
                            None
                        };
                        self.expect(TokenKind::Eq)?;
                        let value = self.parse_expr()?;
                        let span = start.merge(value.span);
                        Ok(Stmt::LetTuple {
                            names,
                            ty,
                            value,
                            is_mut,
                            span,
                        })
                    })();
                    if let Ok(stmt) = tuple_try {
                        if self.peek_non_nl().kind != TokenKind::Else {
                            return Ok(stmt);
                        }
                    }
                    self.pos = after_kw;
                    return self.parse_let_else(start, is_mut);
                }
                let (name, nspan) = self.expect_ident()?;
                let ty = if self.peek().kind != TokenKind::Eq {
                    Some(self.parse_type_expr()?)
                } else {
                    None
                };
                self.expect(TokenKind::Eq)?;
                let value = self.parse_expr()?;
                if ty.is_none() && self.peek_non_nl().kind == TokenKind::Else {
                    self.pos = after_kw;
                    return self.parse_let_else(start, is_mut);
                }
                let span = start.merge(value.span);
                if name == "_" {
                    return Err(ParseError {
                        message: "standalone `let _ = <expr>` is deprecated; use `discard <expr>` instead".into(),
                        span: start.merge(nspan),
                    });
                }
                Ok(Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                })
            }
            TokenKind::For => self.parse_for_stmt(None),
            TokenKind::Label(_) => self.parse_labeled_stmt(),
            TokenKind::Return => {
                let start = self.bump().span;
                if matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::Semi | TokenKind::RBrace
                ) {
                    Ok(Stmt::Return {
                        value: None,
                        span: start,
                    })
                } else {
                    let val = self.parse_expr()?;
                    let span = start.merge(val.span);
                    Ok(Stmt::Return {
                        value: Some(val),
                        span,
                    })
                }
            }
            TokenKind::Assert => {
                let start = self.bump().span;
                let cond = self.parse_expr()?;
                let proof = if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "by")
                    && self.peek_ahead_non_nl(1).kind == TokenKind::LBrace
                {
                    self.bump();
                    self.skip_newlines();
                    Some(self.parse_block()?)
                } else {
                    None
                };
                let end = proof.as_ref().map(|b| b.span).unwrap_or(cond.span);
                let span = start.merge(end);
                Ok(Stmt::Assert { cond, proof, span })
            }
            TokenKind::While => self.parse_while_stmt(None),
            TokenKind::Break => self.parse_break_stmt(),
            TokenKind::Continue => self.parse_continue_stmt(),
            TokenKind::Defer => {
                let start = self.bump().span;
                self.skip_newlines();
                let body = if self.peek().kind == TokenKind::LBrace {
                    self.parse_block()?
                } else if self.is_discard_stmt_start() {
                    let st = self.parse_stmt()?;
                    let espan = start.merge(self.peek().span);
                    Block {
                        stmts: vec![st],
                        tail: None,
                        span: espan,
                    }
                } else {
                    let expr = self.parse_expr()?;
                    let espan = expr.span;
                    Block {
                        stmts: vec![Stmt::Expr { expr, is_discard: false, span: espan }],
                        tail: None,
                        span: espan,
                    }
                };
                let span = start.merge(body.span);
                Ok(Stmt::Defer { body, span })
            }
            _ => {
                let expr = self.parse_expr()?;
                let span = expr.span;
                Ok(Stmt::Expr { expr, is_discard: false, span })
            }
        }
    }


    pub(super) fn parse_let_else(&mut self, start: Span, is_mut: bool) -> Result<Stmt, ParseError> {
        let pat = self.parse_pattern()?;
        self.expect(TokenKind::Eq)?;
        let scrutinee = self.parse_expr()?;
        self.expect(TokenKind::Else)?;
        let else_blk = self.parse_block()?;
        if !Self::block_diverges(&else_blk) {
            return Err(ParseError {
                message: "the `else` block of `let ... else` must diverge (`return`, `break`, `continue`, or `panic`)".into(),
                span: else_blk.span,
            });
        }
        let span = start.merge(else_blk.span);
        let else_span = else_blk.span;
        let mut names = Vec::new();
        Self::collect_pat_bindings_ordered(&pat, &mut names);
        let else_arm = MatchArm {
            patterns: vec![Pattern::Wildcard(else_span)],
            guard: None,
            body: Expr {
                kind: ExprKind::Block(else_blk),
                span: else_span,
             id: Default::default() },
            span: else_span,
        };
        if names.is_empty() {
            let match_expr = Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![
                        MatchArm {
                            patterns: vec![pat],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Tuple(Vec::new()),
                                span,
                             id: Default::default() },
                            span,
                        },
                        else_arm,
                    ],
                },
                span,
             id: Default::default() };
            Ok(Stmt::Expr {
                expr: match_expr,
                is_discard: false,
                span,
            })
        } else if names.len() == 1 {
            let bind_name = names.remove(0);
            let match_expr = Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![
                        MatchArm {
                            patterns: vec![pat],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Ident(bind_name.clone()),
                                span,
                             id: Default::default() },
                            span,
                        },
                        else_arm,
                    ],
                },
                span,
             id: Default::default() };
            Ok(Stmt::Let {
                name: bind_name,
                ty: None,
                value: match_expr,
                is_mut,
                span,
            })
        } else {
            let tup_elems = names
                .iter()
                .map(|n| Expr {
                    kind: ExprKind::Ident(n.clone()),
                    span,
                 id: Default::default() })
                .collect();
            let match_expr = Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![
                        MatchArm {
                            patterns: vec![pat],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Tuple(tup_elems),
                                span,
                             id: Default::default() },
                            span,
                        },
                        else_arm,
                    ],
                },
                span,
             id: Default::default() };
            Ok(Stmt::LetTuple {
                names,
                ty: None,
                value: match_expr,
                is_mut,
                span,
            })
        }
    }

    pub(super) fn collect_pat_bindings_ordered(pat: &Pattern, out: &mut Vec<String>) {
        match pat {
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. } => {}
            Pattern::Bind { name, pat, .. } => {
                if name != "_" && !out.contains(name) {
                    out.push(name.clone());
                }
                Self::collect_pat_bindings_ordered(pat, out);
            }
            Pattern::Ident(s, _) => {
                if s != "_" && !out.contains(s) {
                    out.push(s.clone());
                }
            }
            Pattern::Variant { binding, .. } => {
                if let Some(b) = binding {
                    if b != "_" && !out.contains(b) {
                        out.push(b.clone());
                    }
                }
            }
            Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
                for p in patterns {
                    Self::collect_pat_bindings_ordered(p, out);
                }
            }
            Pattern::Record { fields, .. } => {
                for (_, p) in fields {
                    Self::collect_pat_bindings_ordered(p, out);
                }
            }
        }
    }

    pub(super) fn parse_break_stmt(&mut self) -> Result<Stmt, ParseError> {
        let start = self.bump().span;
        let mut end = start;
        let label = if let TokenKind::Label(l) = self.peek().kind.clone() {
            end = self.bump().span;
            Some(l)
        } else {
            None
        };
        let value = if !matches!(
            self.peek().kind,
            TokenKind::Newline
                | TokenKind::Semi
                | TokenKind::RBrace
                | TokenKind::Eof
                | TokenKind::Comma
                | TokenKind::RParen
                | TokenKind::RBracket
        ) {
            let v = self.parse_expr()?;
            end = v.span;
            Some(Box::new(v))
        } else {
            None
        };
        Ok(Stmt::Break {
            label,
            value,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_continue_stmt(&mut self) -> Result<Stmt, ParseError> {
        let start = self.bump().span;
        let mut end = start;
        let label = if let TokenKind::Label(l) = self.peek().kind.clone() {
            end = self.bump().span;
            Some(l)
        } else {
            None
        };
        Ok(Stmt::Continue {
            label,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    pub(super) fn parse_labeled_stmt(&mut self) -> Result<Stmt, ParseError> {
        let lbl = match &self.peek().kind {
            TokenKind::Label(l) => l.clone(),
            _ => unreachable!(),
        };
        let start = self.bump().span;
        self.expect(TokenKind::Colon)?;
        self.skip_newlines();
        match &self.peek().kind {
            TokenKind::While => self.parse_while_stmt(Some(lbl)),
            TokenKind::For => self.parse_for_stmt(Some(lbl)),
            TokenKind::Ident(s) if s == "loop" => Err(ParseError {
                message: format!(
                    "labeled `loop` (`'{}: loop {{ ... }}`) has been retired (D-02); use `'{}: while true {{ ... }}` instead",
                    lbl, lbl
                ),
                span: start.merge(self.peek().span),
            }),
            other => Err(ParseError {
                message: format!(
                    "expected `while` or `for` after label `'{}`, found {:?}",
                    lbl, other
                ),
                span: self.peek().span,
            }),
        }
    }

    #[inline(never)]
    pub(super) fn parse_labeled_expr(&mut self) -> Result<Expr, ParseError> {
        let lbl = match &self.peek().kind {
            TokenKind::Label(l) => l.clone(),
            _ => unreachable!(),
        };
        let start = self.bump().span;
        self.expect(TokenKind::Colon)?;
        self.skip_newlines();
        Err(ParseError {
            message: format!(
                "labeled loop expressions (`'{}: loop {{ ... }}`) have been retired (D-02); bind a `var` and use `'{}: while true {{ ... }}` instead",
                lbl, lbl
            ),
            span: start.merge(self.peek().span),
        })
    }

    #[inline(never)]
    pub(super) fn parse_break_expr(&mut self, fallback: Span) -> Result<Expr, ParseError> {
        let br = self.parse_break_stmt()?;
        let sp = match &br {
            Stmt::Break { span, .. } => *span,
            _ => fallback,
        };
        Ok(Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![br],
                tail: None,
                span: sp,
            }),
            span: sp,
         id: Default::default() })
    }

    #[inline(never)]
    pub(super) fn parse_continue_expr(&mut self, fallback: Span) -> Result<Expr, ParseError> {
        let ct = self.parse_continue_stmt()?;
        let sp = match &ct {
            Stmt::Continue { span, .. } => *span,
            _ => fallback,
        };
        Ok(Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![ct],
                tail: None,
                span: sp,
            }),
            span: sp,
         id: Default::default() })
    }

    #[inline(never)]
    pub(super) fn parse_return_expr(&mut self, fallback: Span) -> Result<Expr, ParseError> {
        let start = self.bump().span;
        let ret = if matches!(
            self.peek().kind,
            TokenKind::Newline
                | TokenKind::Semi
                | TokenKind::Comma
                | TokenKind::RBrace
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Eof
        ) || (self.no_struct_lit && self.peek().kind == TokenKind::LBrace)
        {
            Stmt::Return {
                value: None,
                span: start,
            }
        } else {
            let val = self.parse_expr()?;
            let span = start.merge(val.span);
            Stmt::Return {
                value: Some(val),
                span,
            }
        };
        let sp = match &ret {
            Stmt::Return { span, .. } => *span,
            _ => fallback,
        };
        Ok(Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![ret],
                tail: None,
                span: sp,
            }),
            span: sp,
            id: Default::default(),
        })
    }

    #[inline(never)]
    pub(super) fn parse_while_stmt(&mut self, label: Option<String>) -> Result<Stmt, ParseError> {
        let start = self.bump().span;
        if self.eat(&TokenKind::Let) {
            let pat = self.parse_pattern()?;
            self.expect(TokenKind::Eq)?;
            let scrutinee = self.parse_expr_no_struct_lit()?;
            let mut invariants = Vec::new();
            let mut decreases = None;
            loop {
                self.skip_newlines();
                if self.is_kw("invariant") {
                    self.bump();
                    invariants.push(self.parse_expr_no_struct_lit()?);
                } else if self.is_kw("decreases") {
                    self.bump();
                    decreases = Some(Box::new(self.parse_expr_no_struct_lit()?));
                } else {
                    break;
                }
            }
            let body = self.parse_block()?;
            let span = start.merge(body.span);
            let bspan = body.span;
            let match_expr = Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![
                        MatchArm {
                            patterns: vec![pat],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Block(body),
                                span: bspan,
                             id: Default::default() },
                            span: bspan,
                        },
                        MatchArm {
                            patterns: vec![Pattern::Wildcard(bspan)],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Block(Block {
                                    stmts: vec![Stmt::Break {
                                        label: label.clone(),
                                        value: None,
                                        span: bspan,
                                    }],
                                    tail: None,
                                    span: bspan,
                                }),
                                span: bspan,
                             id: Default::default() },
                            span: bspan,
                        },
                    ],
                },
                span,
             id: Default::default() };
            return Ok(Stmt::While {
                label,
                cond: Expr {
                    kind: ExprKind::Bool(true),
                    span: start,
                 id: Default::default() },
                invariants,
                decreases,
                body: Block {
                    stmts: vec![Stmt::Expr {
                        expr: match_expr,
                        is_discard: false,
                        span,
                    }],
                    tail: None,
                    span,
                },
                span,
            });
        }
        let cond = self.parse_expr_no_struct_lit()?;
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            self.skip_newlines();
            if self.is_kw("invariant") {
                self.bump();
                invariants.push(self.parse_expr_no_struct_lit()?);
            } else if self.is_kw("decreases") {
                self.bump();
                decreases = Some(Box::new(self.parse_expr_no_struct_lit()?));
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Stmt::While {
            label,
            cond,
            invariants,
            decreases,
            body,
            span,
        })
    }

    #[inline(never)]
    pub(super) fn parse_for_stmt(&mut self, label: Option<String>) -> Result<Stmt, ParseError> {
        let start = self.bump().span;
        let mut is_indexed_pair = false;
        let binding = if self.peek().kind == TokenKind::LParen {
            self.bump();
            let mut names = Vec::new();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    self.bump();
                    break;
                }
                let (n, _) = self.expect_ident()?;
                names.push(n);
                if !self.eat(&TokenKind::Comma) {
                    self.expect(TokenKind::RParen)?;
                    break;
                }
            }
            ForBinding::Tuple(names)
        } else {
            let (n, _) = self.expect_ident()?;
            if self.eat(&TokenKind::Comma) {
                let (v, _) = self.expect_ident()?;
                is_indexed_pair = true;
                ForBinding::Tuple(vec![n, v])
            } else {
                ForBinding::Ident(n)
            }
        };
        self.expect(TokenKind::In)?;
        // Support BOTH `for row in UPPER_CONST { ... }` (where `{` opens the loop body)
        // AND `for v in RangeIter { cur = 0, limit = 10 } { ... }` (struct-literal iterable
        // followed by `step`/`invariant`/`decreases`/`{`) unambiguously!
        let saved_iter_pos = self.pos;
        let saved_err_len = self.errors.len();
        let iter = match self.parse_expr() {
            Ok(e) if {
                let next = &self.peek_non_nl().kind;
                *next == TokenKind::LBrace
                    || matches!(next, TokenKind::Ident(s) if matches!(s.as_str(), "step" | "invariant" | "decreases"))
            } =>
            {
                e
            }
            _ => {
                self.pos = saved_iter_pos;
                self.errors.truncate(saved_err_len);
                self.parse_expr_no_struct_lit()?
            }
        };
        let step = if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "step") {
            self.bump();
            Some(Box::new(self.parse_expr_no_struct_lit()?))
        } else {
            None
        };
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            self.skip_newlines();
            if self.is_kw("invariant") {
                self.bump();
                invariants.push(self.parse_expr_no_struct_lit()?);
            } else if self.is_kw("decreases") {
                self.bump();
                decreases = Some(Box::new(self.parse_expr_no_struct_lit()?));
            } else {
                break;
            }
        }
        let mut body = self.parse_block()?;
        let span = start.merge(body.span);
        // Zero-cost `for i, x in xs [step s] [invariants] [decreases] { body }` AND
        // `for (i, x) in xs.enumerate() [invariants] [decreases] { body }` desugaring into a
        // counted `for i in 0..len(xs) { let x = xs[i]; ... }` loop (proving `0 <= i < len(xs)` at L0Fast!):
        let indexed_target: Option<(&Expr, &str, &str)> = if is_indexed_pair {
            if let ForBinding::Tuple(ref names) = binding {
                if names.len() == 2 {
                    Some((&iter, names[0].as_str(), names[1].as_str()))
                } else {
                    None
                }
            } else {
                None
            }
        } else if step.is_none() {
            if let ForBinding::Tuple(ref names) = binding {
                if names.len() == 2 {
                    if let ExprKind::Call { callee, args } = &iter.kind {
                        if args.is_empty() {
                            if let ExprKind::Field { target, field } = &callee.kind {
                                if field == "enumerate" {
                                    Some((target.as_ref(), names[0].as_str(), names[1].as_str()))
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        if let Some((target, raw_idx_name, raw_val_name)) = indexed_target {
            let idx_name = if raw_idx_name == "_" {
                self.fresh_synth_ident("__enum_i")
            } else {
                raw_idx_name.to_string()
            };
            let val_name = raw_val_name.to_string();
            let tspan = target.span;
            let is_pure = Self::is_pure_place_expr(target);
            let enum_src_name = if is_pure {
                String::new()
            } else {
                self.fresh_synth_ident("__enum_src")
            };
            let src_expr = if is_pure {
                target.clone()
            } else {
                Expr {
                    kind: ExprKind::Ident(enum_src_name.clone()),
                    span: tspan,
                    id: Default::default(),
                }
            };
            if val_name != "_" {
                let elem_bind = Stmt::Let {
                    name: val_name,
                    ty: None,
                    value: Expr {
                        kind: ExprKind::Index {
                            target: Box::new(src_expr.clone()),
                            index: Box::new(Expr {
                                kind: ExprKind::Ident(idx_name.clone()),
                                span: tspan,
                                id: Default::default(),
                            }),
                        },
                        span: tspan,
                        id: Default::default(),
                    },
                    is_mut: false,
                    span: tspan,
                };
                body.stmts.insert(0, elem_bind);
            }
            let range_iter = Expr {
                kind: ExprKind::Range {
                    start: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: tspan,
                        id: Default::default(),
                    }),
                    end: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("len".into()),
                                span: tspan,
                                id: Default::default(),
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: src_expr.clone(),
                            }],
                        },
                        span: tspan,
                        id: Default::default(),
                    }),
                },
                span: tspan,
                id: Default::default(),
            };
            let for_stmt = Stmt::For {
                label: label.clone(),
                binding: ForBinding::Ident(idx_name),
                iter: range_iter,
                step,
                invariants,
                decreases,
                body,
                span,
            };
            if is_pure {
                return Ok(for_stmt);
            } else {
                let target_owned = target.clone();
                return Ok(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Block(Block {
                            stmts: vec![
                                Stmt::Let {
                                    name: enum_src_name,
                                    ty: None,
                                    value: target_owned,
                                    is_mut: false,
                                    span: tspan,
                                },
                                for_stmt,
                            ],
                            tail: None,
                            span,
                        }),
                        span,
                        id: Default::default(),
                    },
                    is_discard: false,
                    span,
                });
            }
        }
        Ok(Stmt::For {
            label,
            binding,
            iter,
            step,
            invariants,
            decreases,
            body,
            span,
        })
    }

    #[inline(never)]
    pub(super) fn parse_record_pattern(&mut self, full_name: String, start: Span) -> Result<Pattern, ParseError> {
        self.bump(); // `{`
        let mut fields = Vec::new();
        let mut has_rest = false;
        let end = loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                break self.bump().span;
            }
            if self.peek().kind == TokenKind::DotDot {
                self.bump();
                has_rest = true;
                self.skip_newlines();
                let _ = self.eat(&TokenKind::Comma);
                self.skip_newlines();
                break self.expect(TokenKind::RBrace)?.span;
            }
            let (fname, fspan) = self.expect_ident()?;
            let subpat = if self.eat(&TokenKind::Eq) || self.eat(&TokenKind::Colon) {
                self.parse_pattern()?
            } else {
                Pattern::Ident(fname.clone(), fspan)
            };
            fields.push((fname, subpat));
            self.skip_newlines();
            if !self.eat(&TokenKind::Comma) {
                self.skip_newlines();
                break self.expect(TokenKind::RBrace)?.span;
            }
        };
        Ok(Pattern::Record {
            name: full_name,
            fields,
            has_rest,
            span: start.merge(end),
        })
    }

    pub(super) fn block_diverges(blk: &Block) -> bool {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => return true,
                Stmt::Expr { expr, .. } if Self::expr_diverges(expr) => return true,
                _ => {}
            }
        }
        blk.tail.as_ref().is_some_and(|e| Self::expr_diverges(e))
    }

    pub(super) fn expr_diverges(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call { callee, .. } => {
                matches!(&callee.kind, ExprKind::Ident(f) if f == "panic" || f == "unreachable")
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => Self::block_diverges(b),
            ExprKind::If {
                then_block,
                else_branch: Some(eb),
                ..
            } => Self::block_diverges(then_block) && Self::expr_diverges(eb),
            ExprKind::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| Self::expr_diverges(&a.body))
            }
            _ => false,
        }
    }


    /// Parses a Layer-3 `proof { ... }` LCF tactic block, capturing each tactic step (`tactic args...`)
    /// with its exact source `Span` for the kernel elaborator and LSP Live Goal Panel.
    pub(super) fn parse_proof_tactic_block(&mut self) -> Result<(Vec<ProofTacticStep>, Span), ParseError> {
        let _lbrace = self.expect(TokenKind::LBrace)?;
        let mut steps = Vec::new();
        loop {
            while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semi) {
                self.bump();
            }
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok((steps, end));
            }
            if self.peek().kind == TokenKind::Eof {
                return Err(ParseError {
                    message: "unterminated `proof { ... }` block".into(),
                    span: self.peek().span,
                });
            }
            let first = self.bump();
            let start_sp = first.span;
            let mut end_sp = start_sp;
            let tactic = match first.kind {
                TokenKind::Ident(s) => s,
                TokenKind::Type => "type".into(),
                TokenKind::In => "in".into(),
                TokenKind::True => "true".into(),
                TokenKind::False => "false".into(),
                other => {
                    return Err(ParseError {
                        message: format!("expected tactic name inside `proof {{ ... }}`, found `{:?}`", other),
                        span: start_sp,
                    });
                }
            };
            let mut args: Vec<String> = Vec::new();
            let mut paren_depth = 0usize;
            while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                if paren_depth == 0
                    && matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semi)
                {
                    break;
                }
                let tok = self.bump();
                end_sp = tok.span;
                // Handle `<-` arrow (`Lt` followed by `Minus`)
                if tok.kind == TokenKind::Lt && self.peek().kind == TokenKind::Minus {
                    let m = self.bump();
                    end_sp = m.span;
                    args.push("<-".into());
                    continue;
                }
                // Handle qualified dotted names `Nat.zero` / `Eq.refl` / `And.intro`
                if tok.kind == TokenKind::Dot {
                    if let Some(prev) = args.last_mut() {
                        prev.push('.');
                        if let TokenKind::Ident(rhs) = &self.peek().kind {
                            let rhs_s = rhs.clone();
                            let rtok = self.bump();
                            end_sp = rtok.span;
                            prev.push_str(&rhs_s);
                        }
                        continue;
                    }
                }
                match tok.kind {
                    TokenKind::LParen => {
                        paren_depth += 1;
                        args.push("(".into());
                    }
                    TokenKind::RParen => {
                        paren_depth = paren_depth.saturating_sub(1);
                        args.push(")".into());
                    }
                    TokenKind::LBracket => args.push("[".into()),
                    TokenKind::RBracket => args.push("]".into()),
                    TokenKind::Comma => args.push(",".into()),
                    TokenKind::Colon => args.push(":".into()),
                    TokenKind::Eq => args.push("=".into()),
                    TokenKind::EqEq => args.push("==".into()),
                    TokenKind::Plus => args.push("+".into()),
                    TokenKind::Minus => args.push("-".into()),
                    TokenKind::Star => args.push("*".into()),
                    TokenKind::Ident(s) => args.push(s),
                    TokenKind::Int(n) => args.push(n.to_string()),
                    TokenKind::True => args.push("True".into()),
                    TokenKind::False => args.push("False".into()),
                    TokenKind::Type => args.push("Type".into()),
                    _ => {}
                }
            }
            steps.push(ProofTacticStep {
                tactic,
                args,
                span: start_sp.merge(end_sp),
            });
        }
    }
}
