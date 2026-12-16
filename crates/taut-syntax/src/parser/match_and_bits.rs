use super::*;

impl<'a> Parser<'a> {
    /// Parses a `{ ... }` match-arm list (assuming the opening `{` has already been consumed),
    /// supporting normal arms (`pat1 | pat2 [if guard] => expr`) as well as compile-time
    /// spliced arms (`comptime { ... }`, `comptime for ... { ... }`, `comptime if ... { ... }`,
    /// and `macro!(...)`) which expand before verification and codegen (`D-27`).
    pub(super) fn parse_match_arm_list(&mut self) -> Result<(Vec<MatchArm>, Span), ParseError> {
        let mut arms = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok((arms, end));
            }
            if self.peek().kind == TokenKind::Eof {
                return Err(ParseError {
                    message: "unterminated `match` / `quote match_arms` block".into(),
                    span: self.peek().span,
                });
            }
            if self.peek().kind == TokenKind::Comptime {
                let arm_start = self.peek().span;
                let next_kind = &self.peek_ahead_non_nl(1).kind;
                let body = if *next_kind == TokenKind::For {
                    self.parse_comptime_for_match_arms()?
                } else if *next_kind == TokenKind::If {
                    self.parse_comptime_if_match_arms()?
                } else {
                    self.parse_primary()?
                };
                let arm_span = arm_start.merge(body.span);
                arms.push(MatchArm {
                    patterns: Vec::new(),
                    guard: None,
                    body,
                    span: arm_span,
                });
                self.eat_sep();
                continue;
            }
            if self.is_match_arm_macro_call_start() {
                let arm_start = self.peek().span;
                let body = self.parse_postfix()?;
                let arm_span = arm_start.merge(body.span);
                arms.push(MatchArm {
                    patterns: Vec::new(),
                    guard: None,
                    body,
                    span: arm_span,
                });
                self.eat_sep();
                continue;
            }
            let arm_start = self.peek().span;
            let mut patterns = vec![self.parse_pattern()?];
            while self.eat_nl_before_binop(|k| *k == TokenKind::Pipe) {
                self.bump();
                self.skip_newlines();
                patterns.push(self.parse_pattern()?);
            }
            let guard = if self.eat(&TokenKind::If) {
                Some(self.parse_coalesce()?)
            } else {
                None
            };
            self.expect(TokenKind::FatArrow)?;
            let body = if matches!(
                self.peek().kind,
                TokenKind::Return | TokenKind::Break | TokenKind::Continue
            ) {
                self.parse_match_arm_control_flow_expr()?
            } else {
                self.parse_expr()?
            };
            let arm_span = arm_start.merge(body.span);
            arms.push(MatchArm {
                patterns,
                guard,
                body,
                span: arm_span,
            });
            self.eat_sep();
        }
    }

    fn is_match_arm_macro_call_start(&self) -> bool {
        let mut p = self.pos;
        if !matches!(self.tokens.get(p).map(|t| &t.kind), Some(TokenKind::Ident(_))) {
            return false;
        }
        p += 1;
        while matches!(self.tokens.get(p).map(|t| &t.kind), Some(TokenKind::Dot)) {
            p += 1;
            if !matches!(self.tokens.get(p).map(|t| &t.kind), Some(TokenKind::Ident(_))) {
                return false;
            }
            p += 1;
        }
        matches!(self.tokens.get(p).map(|t| &t.kind), Some(TokenKind::Bang))
            && matches!(self.tokens.get(p + 1).map(|t| &t.kind), Some(TokenKind::LParen))
    }

    fn parse_comptime_for_match_arms(&mut self) -> Result<Expr, ParseError> {
        let start = self.bump().span; // `comptime`
        self.skip_newlines();
        self.expect(TokenKind::For)?;
        self.skip_newlines();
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
            format!("({})", names.join(","))
        } else {
            self.expect_ident()?.0
        };
        self.expect(TokenKind::In)?;
        let iter = self.parse_expr_no_struct_lit()?;
        let body_start = self.expect(TokenKind::LBrace)?.span;
        self.quote_items_depth += 1;
        let arms_res = self.parse_match_arm_list();
        self.quote_items_depth -= 1;
        let (inner_arms, end) = arms_res?;
        let blk_span = body_start.merge(end);
        let qexpr = Expr {
            kind: ExprKind::QuoteMatchArms(inner_arms),
            span: blk_span,
            id: Default::default(),
        };
        let body = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(qexpr)),
            span: blk_span,
        };
        Ok(Expr {
            kind: ExprKind::ComptimeFor {
                binding,
                iter: Box::new(iter),
                body,
            },
            span: start.merge(end),
            id: Default::default(),
        })
    }

    fn parse_comptime_if_match_arms(&mut self) -> Result<Expr, ParseError> {
        let start = self.peek().span;
        if self.peek().kind == TokenKind::Comptime {
            self.bump();
            self.skip_newlines();
        }
        self.expect(TokenKind::If)?;
        let cond = self.parse_expr_no_struct_lit()?;
        let then_open = self.expect(TokenKind::LBrace)?.span;
        let (then_arms, then_end) = self.parse_match_arm_list()?;
        let then_span = then_open.merge(then_end);
        let then_block = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr {
                kind: ExprKind::QuoteMatchArms(then_arms),
                span: then_span,
                id: Default::default(),
            })),
            span: then_span,
        };
        let saved_pos = self.pos;
        let else_branch = if self.eat(&TokenKind::Else) {
            self.skip_newlines();
            if self.peek().kind == TokenKind::If || self.peek().kind == TokenKind::Comptime {
                Some(Box::new(self.parse_comptime_if_match_arms()?))
            } else {
                let else_open = self.expect(TokenKind::LBrace)?.span;
                let (else_arms, else_end) = self.parse_match_arm_list()?;
                let else_span = else_open.merge(else_end);
                Some(Box::new(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::QuoteMatchArms(else_arms),
                            span: else_span,
                            id: Default::default(),
                        })),
                        span: else_span,
                    }),
                    span: else_span,
                    id: Default::default(),
                }))
            }
        } else {
            self.pos = saved_pos;
            None
        };
        let end = else_branch.as_ref().map(|e| e.span).unwrap_or(then_span);
        Ok(Expr {
            kind: ExprKind::ComptimeIf {
                cond: Box::new(cond),
                then_block,
                else_branch,
            },
            span: start.merge(end),
            id: Default::default(),
        })
    }

    /// Parses `unquote_ident(<expr>)` in pattern segment position inside `quote match_arms` /
    /// `comptime for` match arms (e.g. `KirOp.unquote_ident(op_name)`).
    pub(super) fn parse_pattern_ident_segment(&mut self) -> Result<(String, Span), ParseError> {
        if self.quote_items_depth > 0
            && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "unquote_ident")
            && matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::LParen)
            )
        {
            let start = self.bump().span;
            self.bump(); // `(`
            self.paren_depth += 1;
            self.skip_newlines();
            let expr_res = self.parse_expr();
            self.skip_newlines();
            let end_res = expr_res.and_then(|expr| {
                let end = self.expect(TokenKind::RParen)?.span;
                Ok((expr, end))
            });
            self.paren_depth -= 1;
            let (expr, end) = end_res?;
            let raw = self
                .src
                .get(expr.span.start..expr.span.end)
                .unwrap_or("")
                .trim();
            return Ok((
                format!(
                    "{}{}{}",
                    crate::UNQUOTE_IDENT_NAME_PREFIX,
                    raw,
                    crate::UNQUOTE_IDENT_END_SENTINEL
                ),
                start.merge(end),
            ));
        }
        self.expect_ident()
    }

    /// Parses `unquote(<expr>)` in full pattern position inside `quote match_arms` /
    /// `comptime for` match arms (e.g. `unquote(row.op) => unquote(row.mnemonic)`).
    pub(super) fn try_parse_unquote_pattern(&mut self) -> Result<Option<Pattern>, ParseError> {
        if self.quote_items_depth == 0 {
            return Ok(None);
        }
        if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "unquote")
            && matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::LParen)
            )
        {
            let start = self.bump().span;
            self.bump(); // `(`
            self.paren_depth += 1;
            self.skip_newlines();
            let expr_res = self.parse_expr();
            self.skip_newlines();
            let end_res = expr_res.and_then(|expr| {
                let end = self.expect(TokenKind::RParen)?.span;
                Ok((expr, end))
            });
            self.paren_depth -= 1;
            let (expr, end) = end_res?;
            let raw = self
                .src
                .get(expr.span.start..expr.span.end)
                .unwrap_or("")
                .trim();
            return Ok(Some(Pattern::Ident(
                format!("{}{}", crate::UNQUOTE_PAT_PREFIX, raw),
                start.merge(end),
            )));
        }
        Ok(None)
    }

    /// Parses and statically validates declarative bitfield packing (`D-27`):
    ///
    /// ```taut
    /// pack_bits[UInt32](
    ///     31..25: funct7,
    ///     24..20: rs2,
    ///     19..15: rs1,
    ///     14..12: funct3,
    ///     11..7:  rd,
    ///     6..0:   0x33,
    /// )
    /// ```
    ///
    /// Supports inclusive MSB..LSB ranges (`hi..lo: expr` and `hi..=lo: expr`) as well as
    /// single-bit entries (`bit: expr`). Validates target width, non-overlapping bit ranges,
    /// and constant literal fit fail-closed at compile time, desugaring directly into
    /// shift/mask/OR arithmetic certified by `L0Fast` (`KernelRule::BvBoundsUnsat`, 0 Z3).
    pub(super) fn parse_pack_bits(&mut self) -> Result<Expr, ParseError> {
        let start = self.bump().span; // `pack_bits`
        self.expect(TokenKind::LBracket)?;
        let target_ty = self.parse_type_expr()?;
        let rbr_span = self.expect(TokenKind::RBracket)?.span;
        let target_name = target_ty.display_name();
        let target_bits: u32 = match target_name.as_str() {
            "UInt8" | "Int8" | "Byte" => 8,
            "UInt16" | "Int16" => 16,
            "UInt32" | "Int32" => 32,
            "UInt64" | "Int64" | "Int" | "USize" | "ISize" => 64,
            _ => {
                return Err(ParseError {
                    message: format!(
                        "`pack_bits[...]` target type must be a fixed-width integer (`UInt8`/`UInt16`/`UInt32`/`UInt64`/`Int8`..`Int64`/`Int`), found `{}`",
                        target_name
                    ),
                    span: start.merge(rbr_span),
                });
            }
        };

        self.expect(TokenKind::LParen)?;
        self.paren_depth += 1;
        let saved_no_struct = self.no_struct_lit;
        self.no_struct_lit = false;

        let parsed = (|| -> Result<(Vec<(u32, u32, Expr)>, u64, u32, Span), ParseError> {
            let mut dyn_fields: Vec<(u32, u32, Expr)> = Vec::new();
            let mut const_bits: u64 = 0;
            let mut used_mask: u128 = 0;
            let mut max_hi: u32 = 0;
            let mut count: usize = 0;

            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    let end = self.bump().span;
                    if count == 0 {
                        return Err(ParseError {
                            message: "`pack_bits` requires at least one bitfield entry".into(),
                            span: start.merge(end),
                        });
                    }
                    return Ok((dyn_fields, const_bits, max_hi, end));
                }

                let hi_tok = self.bump();
                let hi_i64 = match hi_tok.kind {
                    TokenKind::Int(n) if n >= 0 => n,
                    _ => {
                        return Err(ParseError {
                            message: format!(
                                "expected non-negative bit index in `pack_bits`, found {:?}",
                                hi_tok.kind
                            ),
                            span: hi_tok.span,
                        });
                    }
                };
                let (lo_i64, range_span) =
                    if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                        self.bump();
                        let lo_tok = self.bump();
                        let lo_n = match lo_tok.kind {
                            TokenKind::Int(n) if n >= 0 => n,
                            _ => {
                                return Err(ParseError {
                                    message: format!(
                                        "expected non-negative low bit index in `pack_bits` range, found {:?}",
                                        lo_tok.kind
                                    ),
                                    span: lo_tok.span,
                                });
                            }
                        };
                        (lo_n, hi_tok.span.merge(lo_tok.span))
                    } else {
                        (hi_i64, hi_tok.span)
                    };

                if hi_i64 < lo_i64 {
                    return Err(ParseError {
                        message: format!(
                            "`pack_bits` bit range must be MSB..LSB (`hi >= lo`), e.g. `31..25` (got `{}..{}`)",
                            hi_i64, lo_i64
                        ),
                        span: range_span,
                    });
                }
                if hi_i64 >= target_bits as i64 {
                    return Err(ParseError {
                        message: format!(
                            "`pack_bits[{}]` bit range `{}..{}` is out of bounds for {}-bit target (`0..={}`)",
                            target_name,
                            hi_i64,
                            lo_i64,
                            target_bits,
                            target_bits - 1
                        ),
                        span: range_span,
                    });
                }
                let hi = hi_i64 as u32;
                let lo = lo_i64 as u32;
                let width = hi - lo + 1;
                let field_bit_mask: u128 = if width == 64 {
                    u64::MAX as u128
                } else {
                    ((1u128 << width) - 1) << lo
                };
                if (used_mask & field_bit_mask) != 0 {
                    let conflict = (used_mask & field_bit_mask).trailing_zeros();
                    return Err(ParseError {
                        message: format!(
                            "`pack_bits` field `{}..{}` overlaps an earlier bitfield at bit {}",
                            hi, lo, conflict
                        ),
                        span: range_span,
                    });
                }
                used_mask |= field_bit_mask;
                if hi > max_hi {
                    max_hi = hi;
                }

                self.expect(TokenKind::Colon)?;
                let val_expr = self.parse_expr()?;
                count += 1;

                // Validate & fold constant integer / bool literals at compile time.
                let const_val_opt: Option<i128> = match &val_expr.kind {
                    ExprKind::Int(n) => Some(*n as i128),
                    ExprKind::Unary {
                        op: UnOp::Neg,
                        expr: inner,
                    } => match &inner.kind {
                        ExprKind::Int(n) => Some(-(*n as i128)),
                        _ => None,
                    },
                    ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
                    _ => None,
                };
                if let Some(cv) = const_val_opt {
                    let max_val: u128 = if width == 64 {
                        u64::MAX as u128
                    } else {
                        (1u128 << width) - 1
                    };
                    if cv < 0 || (cv as u128) > max_val {
                        return Err(ParseError {
                            message: format!(
                                "`pack_bits` constant `{}` does not fit in {}-bit field `{}..{}` (expected `0..={}`)",
                                cv, width, hi, lo, max_val
                            ),
                            span: val_expr.span,
                        });
                    }
                    const_bits |= (cv as u64).wrapping_shl(lo);
                } else {
                    dyn_fields.push((lo, width, val_expr));
                }

                self.skip_newlines();
                if !self.eat(&TokenKind::Comma) {
                    let end = self.expect(TokenKind::RParen)?.span;
                    return Ok((dyn_fields, const_bits, max_hi, end));
                }
            }
        })();

        self.no_struct_lit = saved_no_struct;
        self.paren_depth -= 1;
        let (dyn_fields, const_bits, max_hi, end) = parsed?;
        let full_span = start.merge(end);

        let use_u64 = target_bits == 64 && max_hi == 63;
        let work_ty_name = if use_u64 { "UInt64" } else { "Int" };
        let make_work_ty = |sp: Span| TypeExpr::Named {
            name: work_ty_name.into(),
            version: None,
            args: Vec::new(),
            span: sp,
        };

        let mut terms: Vec<Expr> = Vec::with_capacity(dyn_fields.len() + 1);
        if const_bits != 0 {
            let lit = if use_u64 {
                Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(Expr {
                            kind: ExprKind::Int(const_bits as i64),
                            span: full_span,
                            id: Default::default(),
                        }),
                        ty: make_work_ty(full_span),
                        mode: CastMode::Wrapping,
                    },
                    span: full_span,
                    id: Default::default(),
                }
            } else {
                Expr {
                    kind: ExprKind::Int(const_bits as i64),
                    span: full_span,
                    id: Default::default(),
                }
            };
            terms.push(lit);
        }

        for (lo, width, val_expr) in dyn_fields {
            let vspan = val_expr.span;
            let as_work = match &val_expr.kind {
                ExprKind::Cast { ty, .. } if ty.display_name() == work_ty_name => val_expr,
                _ => Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(val_expr),
                        ty: make_work_ty(vspan),
                        mode: CastMode::CheckedTrap,
                    },
                    span: vspan,
                    id: Default::default(),
                },
            };
            let masked = if width == 64 {
                as_work
            } else {
                let mask_u64 = (1u64 << width) - 1;
                let mask_expr = if use_u64 {
                    Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(Expr {
                                kind: ExprKind::Int(mask_u64 as i64),
                                span: vspan,
                                id: Default::default(),
                            }),
                            ty: make_work_ty(vspan),
                            mode: CastMode::Wrapping,
                        },
                        span: vspan,
                        id: Default::default(),
                    }
                } else {
                    Expr {
                        kind: ExprKind::Int(mask_u64 as i64),
                        span: vspan,
                        id: Default::default(),
                    }
                };
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::BitAnd,
                        left: Box::new(as_work),
                        right: Box::new(mask_expr),
                    },
                    span: vspan,
                    id: Default::default(),
                }
            };
            let shifted = if lo == 0 {
                masked
            } else {
                let shift_expr = if use_u64 {
                    Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(Expr {
                                kind: ExprKind::Int(lo as i64),
                                span: vspan,
                                id: Default::default(),
                            }),
                            ty: make_work_ty(vspan),
                            mode: CastMode::Proved,
                        },
                        span: vspan,
                        id: Default::default(),
                    }
                } else {
                    Expr {
                        kind: ExprKind::Int(lo as i64),
                        span: vspan,
                        id: Default::default(),
                    }
                };
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Shl,
                        left: Box::new(masked),
                        right: Box::new(shift_expr),
                    },
                    span: vspan,
                    id: Default::default(),
                }
            };
            terms.push(shifted);
        }

        let combined = if terms.is_empty() {
            Expr {
                kind: ExprKind::Int(0),
                span: full_span,
                id: Default::default(),
            }
        } else {
            let mut iter = terms.into_iter();
            let mut acc = iter.next().unwrap();
            for t in iter {
                let sp = acc.span.merge(t.span);
                acc = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::BitOr,
                        left: Box::new(acc),
                        right: Box::new(t),
                    },
                    span: sp,
                    id: Default::default(),
                };
            }
            acc
        };

        if target_name == work_ty_name || (!use_u64 && target_name == "Int64") {
            Ok(combined)
        } else {
            Ok(Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(combined),
                    ty: target_ty,
                    mode: CastMode::CheckedTrap,
                },
                span: full_span,
                id: Default::default(),
            })
        }
    }

    pub(super) fn desugar_float_round_as_opt(
        &mut self,
        recv: Expr,
        op_name: &str,
        target_ty: TypeExpr,
        span: Span,
    ) -> Result<Expr, ParseError> {
        let method_name = match op_name {
            "trunc_as" => "trunc_as_int",
            "round_as" => "round_as_int",
            "floor_as" => "floor_as_int",
            _ => "ceil_as_int",
        };
        let base_call = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Field {
                        target: Box::new(recv),
                        field: method_name.into(),
                    },
                    span,
                    id: Default::default(),
                }),
                args: Vec::new(),
            },
            span,
            id: Default::default(),
        };
        let tname = match &target_ty {
            TypeExpr::Named { name, args, .. } if args.is_empty() => name.as_str(),
            _ => {
                return Err(ParseError {
                    message: format!(
                        "`.{}?({})` requires an integer target type (`Int`, `Int64`, `Int32`, `UInt8`, ...)",
                        op_name,
                        target_ty.display_name()
                    ),
                    span: target_ty.span(),
                });
            }
        };
        if matches!(tname, "Int" | "Int64" | "ISize") {
            return Ok(base_call);
        }
        let Some(sk) = crate::layout::ScalarKind::from_name(tname).filter(|s| s.is_int()) else {
            return Err(ParseError {
                message: format!(
                    "`.{}?({})` requires an integer target type (`Int`, `Int64`, `Int32`, `UInt8`, ...)",
                    op_name, tname
                ),
                span: target_ty.span(),
            });
        };
        let (lo, hi) = (sk.min_i128().unwrap(), sk.max_i128().unwrap());
        let bind = self.fresh_synth_ident("__f2i");
        let bind_ident = || Expr {
            kind: ExprKind::Ident(bind.clone()),
            span,
            id: Default::default(),
        };
        let cast_val = Expr {
            kind: ExprKind::Cast {
                expr: Box::new(bind_ident()),
                ty: target_ty.clone(),
                mode: CastMode::Proved,
            },
            span,
            id: Default::default(),
        };
        let some_cast = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("Some".into()),
                    span,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: cast_val,
                }],
            },
            span,
            id: Default::default(),
        };
        let none_expr = || Expr {
            kind: ExprKind::Ident("None".into()),
            span,
            id: Default::default(),
        };
        let cond = if hi <= i64::MAX as i128 && lo >= i64::MIN as i128 {
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(bind_ident()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(lo as i64),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Le,
                            left: Box::new(bind_ident()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(hi as i64),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            }
        } else {
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(bind_ident()),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            }
        };
        let some_body = Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(some_cast)),
                    span,
                },
                else_branch: Some(Box::new(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(none_expr())),
                        span,
                    }),
                    span,
                    id: Default::default(),
                })),
            },
            span,
            id: Default::default(),
        };
        Ok(Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(base_call),
                arms: vec![
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "Some".into(),
                            binding: Some(bind),
                            span,
                        }],
                        guard: None,
                        body: some_body,
                        span,
                    },
                    MatchArm {
                        patterns: vec![Pattern::Variant {
                            name: "None".into(),
                            binding: None,
                            span,
                        }],
                        guard: None,
                        body: none_expr(),
                        span,
                    },
                ],
            },
            span,
            id: Default::default(),
        })
    }
}
