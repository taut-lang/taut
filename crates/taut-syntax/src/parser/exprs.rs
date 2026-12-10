use super::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.enter_parse_depth()?;
        let res = self.parse_implies();
        self.leave_parse_depth();
        res
    }

    pub(super) fn parse_implies(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_range()?;
        if self.peek().kind == TokenKind::FatArrow {
            return self.parse_implies_rhs(left);
        }
        Ok(left)
    }

    #[inline(never)]
    fn parse_implies_rhs(&mut self, left: Expr) -> Result<Expr, ParseError> {
        self.bump();
        let right = self.parse_expr()?;
        let span = left.span.merge(right.span);
        Ok(Expr {
            kind: ExprKind::Binary {
                op: BinOp::Implies,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
            id: Default::default(),
        })
    }

    pub(super) fn parse_range(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_coalesce()?;
        if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
            return self.parse_range_rhs(left);
        }
        Ok(left)
    }

    #[inline(never)]
    fn parse_range_rhs(&mut self, left: Expr) -> Result<Expr, ParseError> {
        let inclusive = self.bump().kind == TokenKind::DotDotEq;
        let right = self.parse_coalesce()?;
        if !inclusive {
            let span = left.span.merge(right.span);
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Box::new(left),
                    end: Box::new(right),
                },
                span,
                id: Default::default(),
            });
        }
        let rspan = right.span;
        let span = left.span.merge(rspan);
        let excl_end = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(right),
                right: Box::new(Expr {
                    kind: ExprKind::Int(1),
                    span: rspan,
                    id: Default::default(),
                }),
            },
            span: rspan,
            id: Default::default(),
        };
        Ok(Expr {
            kind: ExprKind::Range {
                start: Box::new(left),
                end: Box::new(excl_end),
            },
            span,
            id: Default::default(),
        })
    }

    /// Checks whether the next token (either immediately or after one or more newlines)
    /// satisfies `pred`. When a newline precedes a matching unambiguous infix binary operator,
    /// consumes the newlines so leading-operator continuation lines (`if a\n && b`) parse cleanly.
    pub(super) fn eat_nl_before_binop(&mut self, pred: impl Fn(&TokenKind) -> bool) -> bool {
        if pred(&self.peek().kind) {
            return true;
        }
        if self.peek().kind == TokenKind::Newline && pred(&self.peek_ahead_non_nl(0).kind) {
            self.skip_newlines();
            return true;
        }
        false
    }

    pub(super) fn parse_coalesce(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_binop_prec(1)?;
        if self.eat_nl_before_binop(|k| *k == TokenKind::QuestionQuestion) {
            return self.parse_coalesce_rhs(left);
        }
        Ok(left)
    }

    #[inline(never)]
    fn parse_coalesce_rhs(&mut self, left: Expr) -> Result<Expr, ParseError> {
        self.bump();
        self.skip_newlines();
        self.enter_parse_depth()?;
        let right_res = self.parse_coalesce();
        self.leave_parse_depth();
        let right = right_res?;
        let span = left.span.merge(right.span);
        let bind_name = format!("__coal_{}", span.start);
        Ok(Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(left),
                arms: vec![
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "Some".into(),
                            binding: Some(bind_name.clone()),
                            span,
                        }],
                        guard: None,
                        body: Expr {
                            kind: ExprKind::Ident(bind_name),
                            span,
                            id: Default::default(),
                        },
                        span,
                    },
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "None".into(),
                            binding: None,
                            span,
                        }],
                        guard: None,
                        body: right,
                        span,
                    },
                ],
            },
            span,
            id: Default::default(),
        })
    }

    fn peek_binop(&mut self, min_bp: u8) -> Option<(BinOp, u8)> {
        let k = &self.peek().kind;
        let direct = match k {
            TokenKind::PipePipe => Some((BinOp::Or, 1)),
            TokenKind::AmpAmp => Some((BinOp::And, 2)),
            TokenKind::Pipe => Some((BinOp::BitOr, 3)),
            TokenKind::Caret => Some((BinOp::BitXor, 4)),
            TokenKind::Amp => Some((BinOp::BitAnd, 5)),
            TokenKind::EqEq => Some((BinOp::Eq, 6)),
            TokenKind::BangEq => Some((BinOp::Ne, 6)),
            TokenKind::Lt => Some((BinOp::Lt, 6)),
            TokenKind::Le => Some((BinOp::Le, 6)),
            TokenKind::Gt => Some((BinOp::Gt, 6)),
            TokenKind::Ge => Some((BinOp::Ge, 6)),
            TokenKind::Shl => Some((BinOp::Shl, 7)),
            TokenKind::Shr => Some((BinOp::Shr, 7)),
            TokenKind::Plus => Some((BinOp::Add, 8)),
            TokenKind::Minus => Some((BinOp::Sub, 8)),
            TokenKind::PlusPlus => Some((BinOp::Concat, 8)),
            TokenKind::Star => Some((BinOp::Mul, 9)),
            TokenKind::Slash => Some((BinOp::Div, 9)),
            TokenKind::Percent => Some((BinOp::Mod, 9)),
            TokenKind::At => Some((BinOp::MatMul, 9)),
            _ => None,
        };
        if let Some((op, bp)) = direct {
            return if bp >= min_bp { Some((op, bp)) } else { None };
        }
        if *k == TokenKind::Newline {
            let next_k = &self.peek_ahead_non_nl(0).kind;
            let nl_op = match next_k {
                TokenKind::PipePipe => Some((BinOp::Or, 1)),
                TokenKind::AmpAmp => Some((BinOp::And, 2)),
                TokenKind::Pipe if self.paren_depth > 0 => Some((BinOp::BitOr, 3)),
                TokenKind::Caret => Some((BinOp::BitXor, 4)),
                TokenKind::Amp => Some((BinOp::BitAnd, 5)),
                TokenKind::EqEq => Some((BinOp::Eq, 6)),
                TokenKind::BangEq => Some((BinOp::Ne, 6)),
                TokenKind::Lt => Some((BinOp::Lt, 6)),
                TokenKind::Le => Some((BinOp::Le, 6)),
                TokenKind::Gt => Some((BinOp::Gt, 6)),
                TokenKind::Ge => Some((BinOp::Ge, 6)),
                TokenKind::Shl => Some((BinOp::Shl, 7)),
                TokenKind::Shr => Some((BinOp::Shr, 7)),
                TokenKind::Plus => Some((BinOp::Add, 8)),
                TokenKind::PlusPlus => Some((BinOp::Concat, 8)),
                TokenKind::Star => Some((BinOp::Mul, 9)),
                TokenKind::Slash => Some((BinOp::Div, 9)),
                TokenKind::Percent => Some((BinOp::Mod, 9)),
                _ => None,
            };
            if let Some((op, bp)) = nl_op {
                if bp >= min_bp {
                    self.skip_newlines();
                    return Some((op, bp));
                }
            }
        }
        None
    }

    pub(super) fn fold_concat_balanced(mut terms: Vec<Expr>) -> Expr {
        debug_assert!(!terms.is_empty());
        if terms.len() <= 3 {
            let mut iter = terms.into_iter();
            let mut acc = iter.next().unwrap();
            for right in iter {
                let span = acc.span.merge(right.span);
                acc = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Concat,
                        left: Box::new(acc),
                        right: Box::new(right),
                    },
                    span,
                    id: Default::default(),
                };
            }
            return acc;
        }
        let mid = terms.len() / 2;
        let right_terms = terms.split_off(mid);
        let left = Self::fold_concat_balanced(terms);
        let right = Self::fold_concat_balanced(right_terms);
        let span = left.span.merge(right.span);
        Expr {
            kind: ExprKind::Binary {
                op: BinOp::Concat,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
            id: Default::default(),
        }
    }

    /// Iterative Pratt precedence-climbing parser covering `||` (bp 1) through `* / % @` (bp 9),
    /// eliminating 8 recursive stack frames per expression and accelerating all `.taut` parsing.
    fn parse_binop_prec(&mut self, min_bp: u8) -> Result<Expr, ParseError> {
        let mut left = self.parse_cast()?;
        while let Some((op, bp)) = self.peek_binop(min_bp) {
            if op == BinOp::Concat {
                left = self.parse_concat_chain(left, bp)?;
                continue;
            }
            self.bump();
            self.skip_newlines();
            let right = self.parse_binop_prec(bp + 1)?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
                id: Default::default(),
            };
        }
        Ok(left)
    }

    #[inline(never)]
    fn parse_concat_chain(&mut self, left: Expr, bp: u8) -> Result<Expr, ParseError> {
        let mut terms = vec![left];
        loop {
            self.bump();
            self.skip_newlines();
            terms.push(self.parse_binop_prec(bp + 1)?);
            match self.peek().kind {
                TokenKind::PlusPlus => continue,
                TokenKind::Newline if self.peek_ahead_non_nl(0).kind == TokenKind::PlusPlus => {
                    self.skip_newlines();
                    continue;
                }
                _ => break,
            }
        }
        Ok(Self::fold_concat_balanced(terms))
    }

    pub(super) fn parse_cast(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_unary()?;
        while self.peek().kind == TokenKind::As {
            left = self.parse_cast_rhs(left)?;
        }
        Ok(left)
    }

    #[inline(never)]
    fn parse_cast_rhs(&mut self, left: Expr) -> Result<Expr, ParseError> {
        self.bump();
        let is_try = self.eat(&TokenKind::Question);
        let ty = self.parse_type_expr()?;
        let end = match &ty {
            TypeExpr::Named { span, .. }
            | TypeExpr::Dyn { span, .. }
            | TypeExpr::Tuple(_, span)
            | TypeExpr::Fn { span, .. }
            | TypeExpr::Array { span, .. } => *span,
        };
        let span = left.span.merge(end);
        Ok(Expr {
            kind: if is_try {
                ExprKind::TryCast {
                    expr: Box::new(left),
                    ty,
                }
            } else {
                ExprKind::Cast {
                    expr: Box::new(left),
                    ty,
                }
            },
            span,
            id: Default::default(),
        })
    }

    pub(super) fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        self.skip_newlines();
        if !matches!(
            self.peek().kind,
            TokenKind::Minus | TokenKind::Bang | TokenKind::Tilde | TokenKind::Await
        ) {
            return self.parse_postfix();
        }
        self.parse_unary_chain()
    }

    #[inline(never)]
    fn parse_unary_chain(&mut self) -> Result<Expr, ParseError> {
        enum PrefixOp {
            Neg(Span),
            Not(Span),
            BitNot(Span),
            Await(Span),
        }
        let mut ops: Vec<PrefixOp> = Vec::new();
        loop {
            self.skip_newlines();
            let op = match self.peek().kind {
                TokenKind::Minus => PrefixOp::Neg(self.bump().span),
                TokenKind::Bang => PrefixOp::Not(self.bump().span),
                TokenKind::Tilde => PrefixOp::BitNot(self.bump().span),
                TokenKind::Await => PrefixOp::Await(self.bump().span),
                _ => break,
            };
            if self.recursion_depth + ops.len() >= MAX_PARSE_DEPTH {
                return Err(ParseError {
                    message: format!(
                        "syntax nesting depth exceeds maximum limit ({})",
                        MAX_PARSE_DEPTH
                    ),
                    span: self.peek().span,
                });
            }
            ops.push(op);
        }
        let mut expr = self.parse_postfix()?;
        while let Some(op) = ops.pop() {
            match op {
                PrefixOp::Neg(start) => {
                    let span = start.merge(expr.span);
                    if matches!(expr.kind, ExprKind::Int(n) if n == i64::MIN) {
                        expr = Expr {
                            kind: ExprKind::Int(i64::MIN),
                            span,
                            id: Default::default(),
                        };
                    } else {
                        expr = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Neg,
                                expr: Box::new(expr),
                            },
                            span,
                            id: Default::default(),
                        };
                    }
                }
                PrefixOp::Not(start) => {
                    let span = start.merge(expr.span);
                    expr = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(expr),
                        },
                        span,
                        id: Default::default(),
                    };
                }
                PrefixOp::BitNot(start) => {
                    let span = start.merge(expr.span);
                    expr = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::BitNot,
                            expr: Box::new(expr),
                        },
                        span,
                        id: Default::default(),
                    };
                }
                PrefixOp::Await(start) => {
                    let span = start.merge(expr.span);
                    expr = Expr {
                        kind: ExprKind::Await(Box::new(expr)),
                        span,
                        id: Default::default(),
                    };
                }
            }
        }
        Ok(expr)
    }

    pub(super) fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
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
                    // Allow fluent multiline `.method()` chaining across newlines
                    let saved = self.pos;
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::Dot {
                        continue;
                    }
                    self.pos = saved;
                    break;
                }
            }
        }
        Ok(expr)
    }

    #[inline(never)]
    fn parse_postfix_macro(&mut self, expr: &Expr) -> Result<Option<Expr>, ParseError> {
        let Some(mname) = expr_to_dotted_name(expr) else {
            return Ok(None);
        };
        self.bump(); // `!`
        self.bump(); // `(`
        let mut args = Vec::new();
        let end = loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                break self.bump().span;
            }
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break self.expect(TokenKind::RParen)?.span;
            }
        };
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
        if self.peek().kind == TokenKind::Await {
            let aspan = self.bump().span;
            let span = expr.span.merge(aspan);
            return Ok((
                Expr {
                    kind: ExprKind::Await(Box::new(expr)),
                    span,
                    id: Default::default(),
                },
                false,
            ));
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
    fn parse_postfix_call(&mut self, expr: Expr) -> Result<Expr, ParseError> {
        self.bump();
        let saved_no_struct = self.no_struct_lit;
        self.no_struct_lit = false;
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
            if valid
                && (self.peek().kind == TokenKind::LParen
                    || (is_type_head && self.peek().kind == TokenKind::Dot))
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
                let tmp = format!("__sl_t_{}", span.start);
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

    pub(super) fn is_pure_place_expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Field { target, .. } => Self::is_pure_place_expr(target),
            _ => false,
        }
    }

    pub(super) fn parse_numeric_suffix(&mut self, lit_end: usize, is_float: bool) -> Option<(&'static str, Span)> {
        let next = self.peek();
        if next.span.start != lit_end {
            return None;
        }
        let TokenKind::Ident(s) = &next.kind else {
            return None;
        };
        let ty_name = match s.as_str() {
            "f16" => "Float16",
            "bf16" => "BFloat16",
            "f32" => "Float32",
            "f64" => "Float64",
            "i8" if !is_float => "Int8",
            "i16" if !is_float => "Int16",
            "i32" if !is_float => "Int32",
            "i64" if !is_float => "Int64",
            "u8" if !is_float => "UInt8",
            "u16" if !is_float => "UInt16",
            "u32" if !is_float => "UInt32",
            "u64" if !is_float => "UInt64",
            "usize" if !is_float => "USize",
            _ => return None,
        };
        let span = self.bump().span;
        Some((ty_name, span))
    }

    #[inline(never)]
    pub(super) fn parse_quantifier_expr(
        &mut self,
        is_forall: bool,
        is_bounded_quant: bool,
        start_span: Span,
    ) -> Result<Expr, ParseError> {
        self.bump();
        let (var, _) = self.expect_ident()?;
        let (var_ty, lo, hi) = if is_bounded_quant {
            self.expect(TokenKind::In)?;
            let range_expr = self.parse_range()?;
            let (lo, hi) = match range_expr.kind {
                ExprKind::Range { start, end } => (start, end),
                _ => {
                    return Err(ParseError {
                        message: "quantifier requires a `lo..hi` range after `in`".into(),
                        span: range_expr.span,
                    });
                }
            };
            (None, lo, hi)
        } else {
            let ty = self.parse_type_expr()?;
            let dummy_lo = Box::new(Expr {
                kind: ExprKind::Int(0),
                span: start_span,
                id: Default::default(),
            });
            let dummy_hi = Box::new(Expr {
                kind: ExprKind::Int(0),
                span: start_span,
                id: Default::default(),
            });
            (Some(Box::new(ty)), dummy_lo, dummy_hi)
        };
        let mut triggers = Vec::new();
        self.skip_newlines();
        while self.peek().kind == TokenKind::At {
            let attrs = self.parse_attrs()?;
            for a in attrs {
                if a.name == "verify.trigger"
                    || a.name == "trigger"
                    || a.name.ends_with(".trigger")
                {
                    for arg in a.args {
                        triggers.push(arg.value);
                    }
                } else {
                    return Err(ParseError {
                        message: format!(
                            "unexpected attribute `@{}` on quantifier (expected `@verify.trigger(...)`)",
                            a.name
                        ),
                        span: a.span,
                    });
                }
            }
            self.skip_newlines();
        }
        let body = if self.peek().kind == TokenKind::Colon {
            self.bump();
            self.parse_expr()?
        } else if self.peek().kind == TokenKind::LBrace {
            let blk = self.parse_block()?;
            if blk.stmts.is_empty() {
                if let Some(tail) = blk.tail {
                    *tail
                } else {
                    Expr {
                        kind: ExprKind::Bool(true),
                        span: blk.span,
                        id: Default::default(),
                    }
                }
            } else {
                Expr {
                    kind: ExprKind::Block(blk),
                    span: start_span,
                    id: Default::default(),
                }
            }
        } else {
            return Err(ParseError {
                message: "quantifier expects `:` or `{ ... }` body".into(),
                span: self.peek().span,
            });
        };
        let end = body.span;
        Ok(Expr {
            kind: ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body: Box::new(body),
            },
            span: start_span.merge(end),
            id: Default::default(),
        })
    }

    pub(super) fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(n) => self.parse_primary_int(n, tok.span),
            TokenKind::Float(bits) => self.parse_primary_float(bits, tok.span),
            TokenKind::True => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Bool(true),
                    span: tok.span,
                    id: Default::default(),
                })
            }
            TokenKind::False => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Bool(false),
                    span: tok.span,
                    id: Default::default(),
                })
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Str(s),
                    span: tok.span,
                    id: Default::default(),
                })
            }
            TokenKind::FStr(tpl) => {
                self.bump();
                self.desugar_fstring(&tpl, tok.span)
            }
            TokenKind::PipePipe => self.parse_primary_empty_lambda(),
            TokenKind::Pipe => self.parse_primary_lambda(),
            TokenKind::If => self.parse_primary_if(tok.span),
            TokenKind::Match => self.parse_primary_match(tok.span),
            TokenKind::LParen => self.parse_primary_paren(tok.span),
            TokenKind::LBracket => self.parse_primary_list(tok.span),
            TokenKind::Comptime => self.parse_primary_comptime(),
            TokenKind::Unsafe => {
                let start = self.bump().span;
                let blk = self.parse_block()?;
                let span = start.merge(blk.span);
                Ok(Expr {
                    kind: ExprKind::Unsafe(blk),
                    span,
                    id: Default::default(),
                })
            }
            TokenKind::LBrace => {
                let blk = self.parse_block()?;
                let span = blk.span;
                Ok(Expr {
                    kind: ExprKind::Block(blk),
                    span,
                    id: Default::default(),
                })
            }
            TokenKind::Label(_) => self.parse_labeled_expr(),
            TokenKind::Break => self.parse_break_expr(tok.span),
            TokenKind::Continue => self.parse_continue_expr(tok.span),
            TokenKind::Ident(s) => self.parse_primary_ident(s, tok.span),
            _ => Err(ParseError {
                message: format!("expected expression, found {:?}", tok.kind),
                span: tok.span,
            }),
        }
    }

    #[inline(never)]
    fn parse_primary_int(&mut self, n: i64, span: Span) -> Result<Expr, ParseError> {
        self.bump();
        if let Some((ty_name, sspan)) = self.parse_numeric_suffix(span.end, false) {
            let is_float_ty = matches!(ty_name, "Float16" | "BFloat16" | "Float32" | "Float64");
            let lit = Expr {
                kind: if is_float_ty { ExprKind::Float(n as f64) } else { ExprKind::Int(n) },
                span,
                id: Default::default(),
            };
            return Ok(Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lit),
                    ty: TypeExpr::Named {
                        name: ty_name.into(),
                        args: Vec::new(),
                        version: None,
                        span: sspan,
                    },
                },
                span: span.merge(sspan),
                id: Default::default(),
            });
        }
        if let TokenKind::Ident(u) = &self.peek().kind {
            if matches!(
                u.as_str(),
                "B" | "KiB" | "MiB" | "GiB" | "ms" | "s" | "m" | "items" | "turns" | "batches" | "frames"
            ) {
                let unit = u.clone();
                let uspan = self.bump().span;
                return Ok(Expr {
                    kind: ExprKind::UnitValue { value: n, unit },
                    span: span.merge(uspan),
                    id: Default::default(),
                });
            }
        }
        Ok(Expr {
            kind: ExprKind::Int(n),
            span,
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_float(&mut self, bits: u64, span: Span) -> Result<Expr, ParseError> {
        self.bump();
        let val = f64::from_bits(bits);
        if let Some((ty_name, sspan)) = self.parse_numeric_suffix(span.end, true) {
            let lit = Expr {
                kind: ExprKind::Float(val),
                span,
                id: Default::default(),
            };
            return Ok(Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lit),
                    ty: TypeExpr::Named {
                        name: ty_name.into(),
                        args: Vec::new(),
                        version: None,
                        span: sspan,
                    },
                },
                span: span.merge(sspan),
                id: Default::default(),
            });
        }
        Ok(Expr {
            kind: ExprKind::Float(val),
            span,
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_empty_lambda(&mut self) -> Result<Expr, ParseError> {
        let start = self.bump().span;
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::Lambda {
                params: Vec::new(),
                ret_ty: None,
                body: Box::new(body),
            },
            span,
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_lambda(&mut self) -> Result<Expr, ParseError> {
        let start = self.bump().span;
        let mut params = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::Pipe {
                self.bump();
                break;
            }
            let (pname, pspan) = self.expect_ident()?;
            let pty = if !matches!(self.peek().kind, TokenKind::Comma | TokenKind::Pipe) {
                Some(self.parse_type_expr()?)
            } else {
                None
            };
            params.push(LambdaParam {
                name: pname,
                ty: pty,
                span: pspan,
            });
            if !self.eat(&TokenKind::Comma) {
                self.expect(TokenKind::Pipe)?;
                break;
            }
        }
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::Lambda {
                params,
                ret_ty: None,
                body: Box::new(body),
            },
            span,
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_if(&mut self, if_span: Span) -> Result<Expr, ParseError> {
        self.bump();
        if self.eat(&TokenKind::Let) {
            let pat = self.parse_pattern()?;
            self.expect(TokenKind::Eq)?;
            let scrutinee = self.parse_expr_no_struct_lit()?;
            let then_block = self.parse_block()?;
            let then_span = then_block.span;
            let saved_pos = self.pos;
            let else_branch = if self.eat(&TokenKind::Else) {
                self.skip_newlines();
                if self.peek().kind == TokenKind::If {
                    self.enter_parse_depth()?;
                    let res = self.parse_primary();
                    self.leave_parse_depth();
                    Some(Box::new(res?))
                } else {
                    let blk = self.parse_block()?;
                    let bspan = blk.span;
                    Some(Box::new(Expr {
                        kind: ExprKind::Block(blk),
                        span: bspan,
                        id: Default::default(),
                    }))
                }
            } else {
                self.pos = saved_pos;
                None
            };
            let end = else_branch.as_ref().map(|e| e.span).unwrap_or(then_span);
            let span = if_span.merge(end);
            let else_expr = match else_branch {
                Some(eb) => *eb,
                None => Expr {
                    kind: ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: None,
                        span: then_span,
                    }),
                    span: then_span,
                    id: Default::default(),
                },
            };
            let else_span = else_expr.span;
            return Ok(Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![
                        MatchArm {
                            patterns: vec![pat],
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Block(then_block),
                                span: then_span,
                                id: Default::default(),
                            },
                            span: then_span,
                        },
                        MatchArm {
                            patterns: vec![Pattern::Wildcard(else_span)],
                            guard: None,
                            body: else_expr,
                            span: else_span,
                        },
                    ],
                },
                span,
                id: Default::default(),
            });
        }
        let cond = self.parse_expr_no_struct_lit()?;
        let then_block = self.parse_block()?;
        let saved_pos = self.pos;
        let else_branch = if self.eat(&TokenKind::Else) {
            self.skip_newlines();
            if self.peek().kind == TokenKind::If {
                self.enter_parse_depth()?;
                let res = self.parse_primary();
                self.leave_parse_depth();
                Some(Box::new(res?))
            } else {
                let blk = self.parse_block()?;
                let bspan = blk.span;
                Some(Box::new(Expr {
                    kind: ExprKind::Block(blk),
                    span: bspan,
                    id: Default::default(),
                }))
            }
        } else {
            self.pos = saved_pos;
            None
        };
        let end = else_branch.as_ref().map(|e| e.span).unwrap_or(then_block.span);
        Ok(Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_block,
                else_branch,
            },
            span: if_span.merge(end),
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_match(&mut self, match_span: Span) -> Result<Expr, ParseError> {
        self.bump();
        let scrutinee = self.parse_expr_no_struct_lit()?;
        self.expect(TokenKind::LBrace)?;
        let (arms, end) = self.parse_match_arm_list()?;
        Ok(Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span: match_span.merge(end),
            id: Default::default(),
        })
    }

    #[inline(never)]
    fn parse_primary_paren(&mut self, start_span: Span) -> Result<Expr, ParseError> {
        self.bump();
        self.paren_depth += 1;
        let res = (|| -> Result<Expr, ParseError> {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                let end = self.bump().span;
                return Ok(Expr {
                    kind: ExprKind::Tuple(Vec::new()),
                    span: start_span.merge(end),
                    id: Default::default(),
                });
            }
            let first = self.parse_expr()?;
            if self.eat(&TokenKind::Comma) {
                let mut elems = vec![first];
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RParen {
                        let end = self.bump().span;
                        return Ok(Expr {
                            kind: ExprKind::Tuple(elems),
                            span: start_span.merge(end),
                            id: Default::default(),
                        });
                    }
                    elems.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        let end = self.expect(TokenKind::RParen)?.span;
                        return Ok(Expr {
                            kind: ExprKind::Tuple(elems),
                            span: start_span.merge(end),
                            id: Default::default(),
                        });
                    }
                }
            } else {
                self.expect(TokenKind::RParen)?;
                Ok(first)
            }
        })();
        self.paren_depth -= 1;
        res
    }

    #[inline(never)]
    fn parse_primary_list(&mut self, start_span: Span) -> Result<Expr, ParseError> {
        self.bump();
        self.skip_newlines();
        if self.peek().kind == TokenKind::RBracket {
            let end = self.bump().span;
            return Ok(Expr {
                kind: ExprKind::List(Vec::new()),
                span: start_span.merge(end),
                id: Default::default(),
            });
        }
        let first = self.parse_expr()?;
        if self.eat(&TokenKind::Semi) {
            let ltok = self.bump();
            let len = match ltok.kind {
                TokenKind::Int(n) if n >= 0 => n as usize,
                _ => {
                    return Err(ParseError {
                        message: format!(
                            "expected integer array repeat count, found {:?}",
                            ltok.kind
                        ),
                        span: ltok.span,
                    });
                }
            };
            let end = self.expect(TokenKind::RBracket)?.span;
            return Ok(Expr {
                kind: ExprKind::ArrayRepeat {
                    value: Box::new(first),
                    len,
                },
                span: start_span.merge(end),
                id: Default::default(),
            });
        }
        let mut elems = vec![first];
        if self.eat(&TokenKind::Comma) {
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBracket {
                    let end = self.bump().span;
                    return Ok(Expr {
                        kind: ExprKind::List(elems),
                        span: start_span.merge(end),
                        id: Default::default(),
                    });
                }
                elems.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    let end = self.expect(TokenKind::RBracket)?.span;
                    return Ok(Expr {
                        kind: ExprKind::List(elems),
                        span: start_span.merge(end),
                        id: Default::default(),
                    });
                }
            }
        } else {
            let end = self.expect(TokenKind::RBracket)?.span;
            Ok(Expr {
                kind: ExprKind::List(elems),
                span: start_span.merge(end),
                id: Default::default(),
            })
        }
    }

    #[inline(never)]
    fn parse_primary_comptime(&mut self) -> Result<Expr, ParseError> {
        let start = self.bump().span;
        self.skip_newlines();
        if self.peek().kind == TokenKind::If {
            self.bump();
            let cond = self.parse_expr_no_struct_lit()?;
            let then_block = self.parse_block()?;
            let saved_pos = self.pos;
            let else_branch = if self.eat(&TokenKind::Else) {
                self.skip_newlines();
                if self.peek().kind == TokenKind::If || self.peek().kind == TokenKind::Comptime {
                    self.enter_parse_depth()?;
                    let res = self.parse_primary();
                    self.leave_parse_depth();
                    Some(Box::new(res?))
                } else {
                    let blk = self.parse_block()?;
                    let bspan = blk.span;
                    Some(Box::new(Expr {
                        kind: ExprKind::Block(blk),
                        span: bspan,
                        id: Default::default(),
                    }))
                }
            } else {
                self.pos = saved_pos;
                None
            };
            let end = else_branch.as_ref().map(|e| e.span).unwrap_or(then_block.span);
            Ok(Expr {
                kind: ExprKind::ComptimeIf {
                    cond: Box::new(cond),
                    then_block,
                    else_branch,
                },
                span: start.merge(end),
                id: Default::default(),
            })
        } else if self.peek().kind == TokenKind::For {
            self.bump();
            let (binding, _) = self.expect_ident()?;
            self.expect(TokenKind::In)?;
            let iter = self.parse_expr_no_struct_lit()?;
            let body = self.parse_block()?;
            let end = body.span;
            Ok(Expr {
                kind: ExprKind::ComptimeFor {
                    binding,
                    iter: Box::new(iter),
                    body,
                },
                span: start.merge(end),
                id: Default::default(),
            })
        } else {
            let blk = self.parse_block()?;
            let span = start.merge(blk.span);
            Ok(Expr {
                kind: ExprKind::Comptime(blk),
                span,
                id: Default::default(),
            })
        }
    }

    #[inline(never)]
    fn parse_primary_ident(&mut self, s: String, start_span: Span) -> Result<Expr, ParseError> {
        if s == "loop"
            && (self.peek_ahead_non_nl(1).kind == TokenKind::LBrace
                || matches!(&self.peek_ahead_non_nl(1).kind, TokenKind::Ident(k) if k == "invariant"))
        {
            return Err(ParseError {
                message: "`loop { ... }` has been retired (D-02); use `while true { ... }` instead".into(),
                span: start_span,
            });
        }
        if s == "old" && self.peek_ahead_non_nl(1).kind == TokenKind::LParen {
            self.bump();
            self.bump();
            let inner = self.parse_expr()?;
            let end = self.expect(TokenKind::RParen)?.span;
            return Ok(Expr {
                kind: ExprKind::Old(Box::new(inner)),
                span: start_span.merge(end),
                id: Default::default(),
            });
        }
        if s == "pack_bits" && self.peek_ahead_non_nl(1).kind == TokenKind::LBracket {
            return self.parse_pack_bits();
        }
        if s == "quote"
            && matches!(
                &self.peek_ahead_non_nl(1).kind,
                TokenKind::Ident(k)
                    if k == "expr" || k == "items" || k == "match_arms" || k == "arms"
            )
            && self.peek_ahead_non_nl(2).kind == TokenKind::LBrace
        {
            let start = self.bump().span;
            self.skip_newlines();
            let (qkind, _) = self.expect_ident()?;
            self.skip_newlines();
            if qkind == "expr" {
                let blk = self.parse_block()?;
                let span = start.merge(blk.span);
                return Ok(Expr {
                    kind: ExprKind::QuoteExpr(blk),
                    span,
                    id: Default::default(),
                });
            } else if qkind == "match_arms" || qkind == "arms" {
                self.expect(TokenKind::LBrace)?;
                self.quote_items_depth += 1;
                let arms_res = self.parse_match_arm_list();
                self.quote_items_depth -= 1;
                let (qarms, end) = arms_res?;
                return Ok(Expr {
                    kind: ExprKind::QuoteMatchArms(qarms),
                    span: start.merge(end),
                    id: Default::default(),
                });
            } else {
                self.expect(TokenKind::LBrace)?;
                self.quote_items_depth += 1;
                let mut qitems = Vec::new();
                let res = loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBrace {
                        let end = self.bump().span;
                        break Ok(Expr {
                            kind: ExprKind::QuoteItems(qitems),
                            span: start.merge(end),
                            id: Default::default(),
                        });
                    }
                    match self.parse_items() {
                        Ok(its) => qitems.extend(its),
                        Err(e) => break Err(e),
                    }
                };
                self.quote_items_depth -= 1;
                return res;
            }
        }
        let is_quant_kw = s == "forall" || s == "exists";
        let is_bounded_quant = is_quant_kw
            && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_))
            && self.peek_ahead_non_nl(2).kind == TokenKind::In;
        let is_unbounded_quant = is_quant_kw
            && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_))
            && matches!(
                &self.peek_ahead_non_nl(2).kind,
                TokenKind::Ident(tn) if tn.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            );
        if is_bounded_quant || is_unbounded_quant {
            return self.parse_quantifier_expr(s == "forall", is_bounded_quant, start_span);
        }
        self.bump();
        let is_upper = s.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        let version = if !self.no_struct_lit
            && is_upper
            && self.peek().kind == TokenKind::At
            && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_))
            && self.peek_ahead_non_nl(2).kind == TokenKind::LBrace
        {
            self.bump();
            Some(self.expect_ident()?.0)
        } else {
            None
        };
        if !self.no_struct_lit && is_upper && self.peek().kind == TokenKind::LBrace {
            self.bump();
            let mut fields = Vec::new();
            let mut spread: Option<Box<Expr>> = None;
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBrace {
                    let end = self.bump().span;
                    return Ok(Expr {
                        kind: if let Some(base) = spread {
                            ExprKind::RecordUpdate {
                                name: s,
                                version,
                                base,
                                fields,
                            }
                        } else {
                            ExprKind::RecordLit {
                                name: s,
                                version,
                                fields,
                            }
                        },
                        span: start_span.merge(end),
                        id: Default::default(),
                    });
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
                    TokenKind::Comma | TokenKind::RBrace | TokenKind::Semi | TokenKind::Newline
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
            }
        }
        Ok(Expr {
            kind: ExprKind::Ident(s),
            span: start_span,
            id: Default::default(),
        })
    }

    pub(super) fn parse_match_arm_control_flow_expr(&mut self) -> Result<Expr, ParseError> {
        let tok = self.peek().clone();
        let stmt = match tok.kind {
            TokenKind::Return => {
                let start = self.bump().span;
                if matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::Semi | TokenKind::Comma | TokenKind::RBrace
                ) {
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
                }
            }
            TokenKind::Break => {
                let start = self.bump().span;
                let label = if let TokenKind::Label(lbl) = &self.peek().kind {
                    let s = lbl.clone();
                    self.bump();
                    Some(s)
                } else {
                    None
                };
                if matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::Semi | TokenKind::Comma | TokenKind::RBrace
                ) {
                    Stmt::Break {
                        label,
                        value: None,
                        span: start,
                    }
                } else {
                    let val = self.parse_expr()?;
                    let span = start.merge(val.span);
                    Stmt::Break {
                        label,
                        value: Some(Box::new(val)),
                        span,
                    }
                }
            }
            TokenKind::Continue => {
                let start = self.bump().span;
                let (label, span) = if let TokenKind::Label(lbl) = &self.peek().kind {
                    let s = lbl.clone();
                    let lsp = self.bump().span;
                    (Some(s), start.merge(lsp))
                } else {
                    (None, start)
                };
                Stmt::Continue { label, span }
            }
            _ => unreachable!("checked by caller"),
        };
        let sp = match &stmt {
            Stmt::Return { span, .. } | Stmt::Break { span, .. } | Stmt::Continue { span, .. } => {
                *span
            }
            _ => tok.span,
        };
        Ok(Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![stmt],
                tail: None,
                span: sp,
            }),
            span: sp,
            id: Default::default(),
        })
    }

    fn eat_int_pattern_suffix(&mut self, int_span: Span) -> Span {
        if let TokenKind::Ident(ref sfx) = self.peek().kind
            && self.peek().span.start == int_span.end
            && matches!(
                sfx.as_str(),
                "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize"
            )
        {
            let sfx_span = self.bump().span;
            int_span.merge(sfx_span)
        } else {
            int_span
        }
    }

    pub(super) fn parse_int_pat_bound(&mut self) -> Result<(i64, Span), ParseError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(n) => {
                self.bump();
                let sp = self.eat_int_pattern_suffix(tok.span);
                Ok((n, sp))
            }
            TokenKind::Minus => {
                self.bump();
                if let TokenKind::Int(n) = self.peek().kind {
                    let nspan = self.bump().span;
                    let nspan = self.eat_int_pattern_suffix(nspan);
                    Ok((n.wrapping_neg(), tok.span.merge(nspan)))
                } else {
                    Err(ParseError {
                        message: "expected integer after `-` in pattern".into(),
                        span: self.peek().span,
                    })
                }
            }
            _ => Err(ParseError {
                message: format!("expected integer bound in range pattern, found {:?}", tok.kind),
                span: tok.span,
            }),
        }
    }

    fn parse_range_pat_bound(
        &mut self,
    ) -> Result<(Option<String>, Option<i64>, Span), ParseError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(_) | TokenKind::Minus => {
                let (v, sp) = self.parse_int_pat_bound()?;
                Ok((None, Some(v), sp))
            }
            TokenKind::Ident(s) => {
                self.bump();
                let mut full_name = s;
                let mut end = tok.span;
                while self.peek().kind == TokenKind::Dot {
                    self.bump();
                    let (part, pspan) = self.expect_ident()?;
                    full_name.push('.');
                    full_name.push_str(&part);
                    end = pspan;
                }
                Ok((Some(full_name), None, tok.span.merge(end)))
            }
            _ => Err(ParseError {
                message: format!(
                    "expected integer or const bound in range pattern, found {:?}",
                    tok.kind
                ),
                span: tok.span,
            }),
        }
    }

    pub(super) fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        self.enter_parse_depth()?;
        let res = self.parse_pattern_inner();
        self.leave_parse_depth();
        res
    }

    fn parse_pattern_inner(&mut self) -> Result<Pattern, ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(_) | TokenKind::Minus => {
                let (lo, lo_span) = self.parse_int_pat_bound()?;
                if matches!(self.peek().kind, TokenKind::DotDotEq | TokenKind::DotDot) {
                    let inclusive = self.peek().kind == TokenKind::DotDotEq;
                    self.bump();
                    let (end_const, end_int, hi_span) = self.parse_range_pat_bound()?;
                    if let Some(hi) = end_int {
                        Ok(Pattern::Range {
                            start: lo,
                            end: hi,
                            inclusive,
                            span: lo_span.merge(hi_span),
                        })
                    } else {
                        Ok(Pattern::ConstRange {
                            start_const: None,
                            start_int: Some(lo),
                            end_const,
                            end_int: None,
                            inclusive,
                            span: lo_span.merge(hi_span),
                        })
                    }
                } else {
                    Ok(Pattern::Int(lo, lo_span))
                }
            }
            TokenKind::True => {
                self.bump();
                Ok(Pattern::Bool(true, tok.span))
            }
            TokenKind::False => {
                self.bump();
                Ok(Pattern::Bool(false, tok.span))
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Pattern::Str(s, tok.span))
            }
            TokenKind::LParen => {
                let start = self.bump().span;
                let mut pats = Vec::new();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RParen {
                        let end = self.bump().span;
                        return Ok(Pattern::Tuple(pats, start.merge(end)));
                    }
                    pats.push(self.parse_pattern()?);
                    if !self.eat(&TokenKind::Comma) {
                        let end = self.expect(TokenKind::RParen)?.span;
                        return Ok(Pattern::Tuple(pats, start.merge(end)));
                    }
                }
            }
            TokenKind::Ident(s) => {
                if let Some(up) = self.try_parse_unquote_pattern()? {
                    return Ok(up);
                }
                let (mut full_name, mut end) = if self.quote_items_depth > 0
                    && s == "unquote_ident"
                    && matches!(
                        self.tokens.get(self.pos + 1).map(|t| &t.kind),
                        Some(TokenKind::LParen)
                    )
                {
                    self.parse_pattern_ident_segment()?
                } else {
                    self.bump();
                    if s == "_" {
                        return Ok(Pattern::Wildcard(tok.span));
                    }
                    (s, tok.span)
                };
                while self.peek().kind == TokenKind::Dot {
                    self.bump();
                    let (part, pspan) = self.parse_pattern_ident_segment()?;
                    full_name.push('.');
                    full_name.push_str(&part);
                    end = pspan;
                }
                if self.peek().kind == TokenKind::LParen {
                    self.bump();
                    let mut subpats = Vec::new();
                    loop {
                        self.skip_newlines();
                        if self.peek().kind == TokenKind::RParen {
                            end = self.bump().span;
                            break;
                        }
                        subpats.push(self.parse_pattern()?);
                        if !self.eat(&TokenKind::Comma) {
                            end = self.expect(TokenKind::RParen)?.span;
                            break;
                        }
                    }
                    if subpats.len() == 1 {
                        match &subpats[0] {
                            Pattern::Ident(bind, _) => {
                                return Ok(Pattern::Variant {
                                    name: full_name,
                                    binding: Some(bind.clone()),
                                    span: tok.span.merge(end),
                                });
                            }
                            Pattern::Wildcard(_) => {
                                return Ok(Pattern::Variant {
                                    name: full_name,
                                    binding: Some("_".into()),
                                    span: tok.span.merge(end),
                                });
                            }
                            _ => {}
                        }
                    }
                    Ok(Pattern::VariantMulti {
                        name: full_name,
                        patterns: subpats,
                        span: tok.span.merge(end),
                    })
                } else if self.peek().kind == TokenKind::LBrace
                    && (full_name.contains('.')
                        || full_name.chars().next().is_some_and(|c| c.is_uppercase()))
                {
                    self.parse_record_pattern(full_name, tok.span)
                } else if !full_name.contains('.') && self.peek().kind == TokenKind::At {
                    self.bump();
                    let sub = self.parse_pattern()?;
                    let sp = tok.span.merge(sub.span());
                    Ok(Pattern::Bind {
                        name: full_name,
                        pat: Box::new(sub),
                        span: sp,
                    })
                } else if full_name.contains('.')
                    || full_name.chars().next().is_some_and(|c| c.is_uppercase())
                {
                    if matches!(self.peek().kind, TokenKind::DotDotEq | TokenKind::DotDot) {
                        let inclusive = self.peek().kind == TokenKind::DotDotEq;
                        self.bump();
                        let (end_const, end_int, hi_span) = self.parse_range_pat_bound()?;
                        Ok(Pattern::ConstRange {
                            start_const: Some(full_name),
                            start_int: None,
                            end_const,
                            end_int,
                            inclusive,
                            span: tok.span.merge(hi_span),
                        })
                    } else {
                        Ok(Pattern::Variant {
                            name: full_name,
                            binding: None,
                            span: tok.span.merge(end),
                        })
                    }
                } else {
                    Ok(Pattern::Ident(full_name, tok.span))
                }
            }
            _ => Err(ParseError {
                message: format!("expected pattern, found {:?}", tok.kind),
                span: tok.span,
            }),
        }
    }


    pub(super) fn skip_byte_lit_bytes(b: &[u8], idx: usize) -> Option<usize> {
        if idx + 2 >= b.len() || b[idx] != b'b' || b[idx + 1] != b'\'' {
            return None;
        }
        let mut j = idx + 2;
        if j < b.len() && b[j] == b'\\' {
            j += 1;
            if j >= b.len() {
                return None;
            }
            j += if b[j] == b'x' { 3 } else { 1 };
        } else {
            j += 1;
        }
        if j < b.len() && b[j] == b'\'' {
            Some(j + 1)
        } else {
            None
        }
    }

    pub(super) fn split_fstring_spec(inner: &str) -> (&str, Option<&str>) {
        let b = inner.as_bytes();
        let mut depth_paren = 0usize;
        let mut depth_brack = 0usize;
        let mut depth_brace = 0usize;
        let mut in_str = false;
        let mut i = 0usize;
        while i < b.len() {
            if in_str {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if b[i] == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if let Some(next_i) = Self::skip_byte_lit_bytes(b, i) {
                i = next_i;
                continue;
            }
            match b[i] {
                b'"' => in_str = true,
                b'(' => depth_paren += 1,
                b')' => depth_paren = depth_paren.saturating_sub(1),
                b'[' => depth_brack += 1,
                b']' => depth_brack = depth_brack.saturating_sub(1),
                b'{' => depth_brace += 1,
                b'}' => depth_brace = depth_brace.saturating_sub(1),
                b':' if depth_paren == 0 && depth_brack == 0 && depth_brace == 0 => {
                    return (&inner[..i], Some(&inner[i + 1..]));
                }
                _ => {}
            }
            i += 1;
        }
        (inner, None)
    }

    pub(super) fn desugar_fstring_spec(inner_expr: Expr, raw_spec: &str, span: Span) -> Result<Expr, ParseError> {
        let spec = raw_spec.trim();
        if spec.is_empty() {
            return Err(ParseError {
                message: "empty format specifier after `:` in f-string".into(),
                span,
            });
        }
        // Float fixed precision: `.Nf` or `.N` (e.g. `:.2f`, `:.1f`, `:.3`)
        if let Some(rest) = spec.strip_prefix('.') {
            let digs = rest
                .strip_suffix('f')
                .or_else(|| rest.strip_suffix('F'))
                .unwrap_or(rest);
            if digs.is_empty() || !digs.bytes().all(|c| c.is_ascii_digit()) {
                return Err(ParseError {
                    message: format!(
                        "unsupported format specifier `:{}` in f-string (supported: .Nf, .N, [0W]d, [0W]x, [0W]X, [0W]b, [0W]o)",
                        spec
                    ),
                    span,
                });
            }
            let prec: i64 = digs.parse().map_err(|_| ParseError {
                message: format!("invalid precision in f-string format specifier `:{}`", spec),
                span,
            })?;
            if !(0..=12).contains(&prec) {
                return Err(ParseError {
                    message: format!("f-string float precision `{}` must be between 0 and 12", prec),
                    span,
                });
            }
            let as_float = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(inner_expr),
                    ty: TypeExpr::Named {
                        name: "Float".into(),
                        args: Vec::new(),
                        version: None,
                        span,
                    },
                },
                span,
             id: Default::default() };
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("float_fmt_fixed".into()),
                        span,
                     id: Default::default() }),
                    args: vec![
                        CallArg { name: None, value: as_float },
                        CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Int(prec),
                                span,
                             id: Default::default() },
                        },
                    ],
                },
                span,
             id: Default::default() });
        }
        // Integer radix / zero-padded formatting: `[0W]x`, `[0W]X`, `[0W]b`, `[0W]o`, `[0W]d`, `0W`
        let last = spec.as_bytes()[spec.len() - 1];
        let (radix, upper, width_str) = match last {
            b'x' => (16i64, 0i64, &spec[..spec.len() - 1]),
            b'X' => (16i64, 1i64, &spec[..spec.len() - 1]),
            b'b' => (2i64, 0i64, &spec[..spec.len() - 1]),
            b'o' => (8i64, 0i64, &spec[..spec.len() - 1]),
            b'd' => (10i64, 0i64, &spec[..spec.len() - 1]),
            c if c.is_ascii_digit() && spec.starts_with('0') => (10i64, 0i64, spec),
            _ => {
                return Err(ParseError {
                    message: format!(
                        "unsupported format specifier `:{}` in f-string (supported: .Nf, .N, [0W]d, [0W]x, [0W]X, [0W]b, [0W]o)",
                        spec
                    ),
                    span,
                });
            }
        };
        let min_width: i64 = if width_str.is_empty() {
            0
        } else if width_str.starts_with('0') && width_str.bytes().all(|c| c.is_ascii_digit()) {
            let w: i64 = width_str.parse().map_err(|_| ParseError {
                message: format!("invalid width in f-string format specifier `:{}`", spec),
                span,
            })?;
            if !(0..=64).contains(&w) {
                return Err(ParseError {
                    message: format!("f-string zero-pad width `{}` must be between 0 and 64", w),
                    span,
                });
            }
            w
        } else {
            return Err(ParseError {
                message: format!(
                    "unsupported format specifier `:{}` in f-string (use zero-pad width like `:04x` or `:04d`)",
                    spec
                ),
                span,
            });
        };
        let as_int = Expr {
            kind: ExprKind::Cast {
                expr: Box::new(inner_expr),
                ty: TypeExpr::Named {
                    name: "Int".into(),
                    args: Vec::new(),
                    version: None,
                    span,
                },
            },
            span,
         id: Default::default() };
        Ok(Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("int_fmt_radix".into()),
                    span,
                 id: Default::default() }),
                args: vec![
                    CallArg { name: None, value: as_int },
                    CallArg { name: None, value: Expr { kind: ExprKind::Int(radix), span , id: Default::default() } },
                    CallArg { name: None, value: Expr { kind: ExprKind::Int(upper), span , id: Default::default() } },
                    CallArg { name: None, value: Expr { kind: ExprKind::Int(min_width), span , id: Default::default() } },
                ],
            },
            span,
         id: Default::default() })
    }

    pub(super) fn desugar_fstring(&self, tpl: &str, span: Span) -> Result<Expr, ParseError> {
        let mut parts: Vec<Expr> = Vec::new();
        let bytes = tpl.as_bytes();
        let mut i = 0usize;
        let mut lit = String::new();
        while i < bytes.len() {
            if bytes[i] == b'{' {
                if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                    lit.push('{');
                    i += 2;
                    continue;
                }
                if !lit.is_empty() {
                    parts.push(Expr {
                        kind: ExprKind::Str(std::mem::take(&mut lit)),
                        span,
                     id: Default::default() });
                }
                i += 1;
                let expr_start = i;
                let mut depth = 1usize;
                let mut in_str = false;
                while i < bytes.len() && depth > 0 {
                    if in_str {
                        if bytes[i] == b'\\' && i + 1 < bytes.len() {
                            i += 2;
                            continue;
                        }
                        if let Some(next_i) = Self::skip_byte_lit_bytes(bytes, i) {
                        i = next_i;
                        continue;
                    }
                    if bytes[i] == b'"' {
                            in_str = false;
                        }
                        i += 1;
                        continue;
                    }
                    if let Some(next_i) = Self::skip_byte_lit_bytes(bytes, i) {
                        i = next_i;
                        continue;
                    }
                    if bytes[i] == b'"' {
                        in_str = true;
                    } else if bytes[i] == b'{' {
                        depth += 1;
                    } else if bytes[i] == b'}' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    i += 1;
                }
                if depth != 0 {
                    return Err(ParseError {
                        message: "unclosed `{` in interpolated f-string".into(),
                        span,
                    });
                }
                let inner_src = &tpl[expr_start..i];
                i += 1; // skip '}'
                let (expr_src, spec_opt) = Self::split_fstring_spec(inner_src);
                let mut inner_toks = crate::lexer::lex(expr_src).map_err(|e| ParseError {
                    message: format!("invalid expression in f-string: {}", e.message),
                    span,
                })?;
                let base_off = span.start + 2 + expr_start;
                for t in &mut inner_toks {
                    t.span.start += base_off;
                    t.span.end += base_off;
                    t.span.line = span.line;
                    t.span.col += span.col + 2 + expr_start;
                    t.span.file_id = span.file_id;
                }
                let mut sub_parser = Parser {
                    src: self.src,
                    tokens: inner_toks,
                    pos: 0,
                    no_struct_lit: false,
                    paren_depth: 0,
                    recursion_depth: self.recursion_depth + 1,
                    quote_items_depth: 0,
                    recover: false,
                    errors: Vec::new(),
                };
                let inner_expr = sub_parser.parse_expr().map_err(|e| ParseError {
                    message: format!("invalid expression in f-string: {}", e.message),
                    span,
                })?;
                sub_parser.skip_newlines();
                if sub_parser.peek().kind != TokenKind::Eof {
                    return Err(ParseError {
                        message: format!(
                            "unexpected trailing token `{:?}` in f-string interpolation",
                            sub_parser.peek().kind
                        ),
                        span,
                    });
                }
                let formatted = if let Some(raw_spec) = spec_opt {
                    Self::desugar_fstring_spec(inner_expr, raw_spec, span)?
                } else {
                    Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(inner_expr),
                                    field: "display".into(),
                                },
                                span,
                             id: Default::default() }),
                            args: Vec::new(),
                        },
                        span,
                     id: Default::default() }
                };
                parts.push(formatted);
            } else if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
                lit.push('}');
                i += 2;
            } else {
                let ch = tpl[i..].chars().next().unwrap();
                lit.push(ch);
                i += ch.len_utf8();
            }
        }
        if !lit.is_empty() || parts.is_empty() {
            parts.push(Expr {
                kind: ExprKind::Str(lit),
                span,
             id: Default::default() });
        }
        Ok(Self::fold_concat_balanced(parts))
    }

}
