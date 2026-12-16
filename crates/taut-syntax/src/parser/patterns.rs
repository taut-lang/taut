use super::*;

impl<'a> Parser<'a> {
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
            TokenKind::Dot => {
                let dot_span = self.bump().span;
                let (vname, vspan) = self.expect_ident()?;
                if !vname.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    return Err(ParseError {
                        message: format!(
                            "target-typed enum shorthand pattern `.{}` must start with an uppercase variant name",
                            vname
                        ),
                        span: dot_span.merge(vspan),
                    });
                }
                let full_name = format!(".{}", vname);
                let mut end = vspan;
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
                                    span: dot_span.merge(end),
                                });
                            }
                            Pattern::Wildcard(_) => {
                                return Ok(Pattern::Variant {
                                    name: full_name,
                                    binding: Some("_".into()),
                                    span: dot_span.merge(end),
                                });
                            }
                            _ => {}
                        }
                    }
                    Ok(Pattern::VariantMulti {
                        name: full_name,
                        patterns: subpats,
                        span: dot_span.merge(end),
                    })
                } else if self.peek().kind == TokenKind::LBrace {
                    self.parse_record_pattern(full_name, dot_span)
                } else {
                    Ok(Pattern::Variant {
                        name: full_name,
                        binding: None,
                        span: dot_span.merge(end),
                    })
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
                    mode: CastMode::Proved,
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
                mode: CastMode::Wrapping,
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

    pub(super) fn desugar_fstring(&mut self, tpl: &str, span: Span) -> Result<Expr, ParseError> {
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
                    in_fn_ret_ty: false,
                    paren_depth: 0,
                    recursion_depth: self.recursion_depth + 1,
                    quote_items_depth: 0,
                    synth_counter: self.synth_counter,
                    recover: false,
                    errors: Vec::new(),
                };
                let inner_expr = sub_parser.parse_expr().map_err(|e| ParseError {
                    message: format!("invalid expression in f-string: {}", e.message),
                    span,
                })?;
                self.synth_counter = sub_parser.synth_counter;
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
