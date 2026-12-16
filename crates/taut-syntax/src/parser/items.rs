use super::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_program(&mut self) -> Result<Program, ParseError> {
        let mut items = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::Eof {
                break;
            }
            match self.parse_items() {
                Ok(parsed) => items.extend(parsed),
                Err(e) if self.recover => {
                    self.errors.push(e);
                    self.sync_to_top_level_item();
                }
                Err(e) => return Err(e),
            }
        }
        Ok(Program {
            items,
            source_files: Vec::new(),
            file_packages: Vec::new(),
            file_pkg_roots: Vec::new(),
            test_file_ids: Vec::new(),
            file_visibility: Vec::new(),
            build_config: BTreeMap::new(),
            comptime_items: Vec::new(),
            comptime_diagnostics: Vec::new(),
            comptime_artifacts: BTreeMap::new(),
            node_provenance: BTreeMap::new(),
            target_cfg: crate::active_target_cfg(),
            target_filtered_files: Default::default(),
            embedded_assets: Vec::new(),
            embedded_dir_consts: BTreeMap::new(),
        })
    }

    pub(super) fn parse_attrs(&mut self) -> Result<Vec<Attr>, ParseError> {
        let mut attrs = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind != TokenKind::At {
                break;
            }
            let start = self.bump().span;
            let (name, end) = self.parse_attr_path()?;
            let mut args = Vec::new();
            let mut full_span = start.merge(end);
            if self.peek().kind == TokenKind::LParen {
                self.bump();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RParen {
                        full_span = full_span.merge(self.bump().span);
                        break;
                    }
                    // Check `key = expr`
                    let is_named = matches!(self.peek().kind, TokenKind::Ident(_))
                        && self.peek_ahead_non_nl(1).kind == TokenKind::Eq;
                    if is_named {
                        let (k, _) = self.expect_ident()?;
                        self.expect(TokenKind::Eq)?;
                        let v = self.parse_expr()?;
                        args.push(AttrArg {
                            key: Some(k),
                            value: v,
                        });
                    } else {
                        let v = self.parse_expr()?;
                        args.push(AttrArg {
                            key: None,
                            value: v,
                        });
                    }
                    if !self.eat(&TokenKind::Comma) {
                        full_span = full_span.merge(self.expect(TokenKind::RParen)?.span);
                        break;
                    }
                }
            }
            attrs.push(Attr {
                name,
                source_name: None,
                args,
                span: full_span,
            });
        }
        Ok(attrs)
    }

    pub(super) fn parse_items(&mut self) -> Result<Vec<Item>, ParseError> {
        let attrs = self.parse_attrs()?;
        if let Some(da) = attrs.iter().find(|a| a.name == "distinct") {
            return Err(ParseError {
                message: "`@distinct` has been retired (`E0452`, D-54): `type Name = Base` is nominal distinct by default; remove `@distinct` or use `alias Name = Base` for a transparent alias".into(),
                span: da.span,
            });
        }
        self.skip_newlines();
        if self.peek().kind == TokenKind::Import
            || (self.peek().kind == TokenKind::Pub
                && self.peek_ahead_non_nl(1).kind == TokenKind::Import)
        {
            if let Some(ea) = attrs.iter().find(|a| a.name == "embed") {
                return Err(ParseError {
                    message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not `import`)".into(),
                    span: ea.span,
                });
            }
            let (is_pub, start) = if self.peek().kind == TokenKind::Pub {
                let ps = self.bump().span;
                self.skip_newlines();
                self.bump();
                (true, ps)
            } else {
                (false, self.bump().span)
            };
            self.skip_newlines();
            let tok = self.peek().clone();
            if let TokenKind::Str(path) = tok.kind {
                self.bump();
                let mut end = tok.span;
                let alias = if self.peek().kind == TokenKind::As {
                    self.bump();
                    let (a, aspan) = self.expect_ident()?;
                    end = aspan;
                    Some(a)
                } else {
                    None
                };
                return Ok(vec![Item::Import {
                    is_pub,
                    path: path.clone(),
                    alias,
                    kind: Some(ImportKind::FilePath(path)),
                    span: start.merge(end),
                }]);
            }
            // Go-style / glob / selective dotted import (optionally `pub import` re-export):
            //   [pub] import pkg.subpkg [as alias]
            //   [pub] import pkg.subpkg.*
            //   [pub] import pkg.subpkg.{Type1, Type2 as T2, fn1}
            let (first_seg, mut end) = self.expect_ident()?;
            let mut segments = vec![first_seg];
            while self.peek().kind == TokenKind::Dot {
                self.bump();
                if self.peek().kind == TokenKind::Star {
                    let sspan = self.bump().span;
                    let path = format!("{}.*", segments.join("."));
                    return Ok(vec![Item::Import {
                        is_pub,
                        path,
                        alias: None,
                        kind: Some(ImportKind::Glob(segments)),
                        span: start.merge(sspan),
                    }]);
                }
                if self.peek().kind == TokenKind::LBrace {
                    self.bump();
                    let mut names = Vec::new();
                    loop {
                        self.skip_newlines();
                        if self.peek().kind == TokenKind::RBrace {
                            end = self.bump().span;
                            break;
                        }
                        let (iname, ispan) = self.expect_ident()?;
                        let mut item_end = ispan;
                        let item_alias = if self.peek().kind == TokenKind::As {
                            self.bump();
                            let (al, aspan) = self.expect_ident()?;
                            item_end = aspan;
                            Some(al)
                        } else {
                            None
                        };
                        names.push(ImportNamed {
                            name: iname,
                            alias: item_alias,
                            span: ispan.merge(item_end),
                        });
                        if !self.eat(&TokenKind::Comma) {
                            self.skip_newlines();
                            end = self.expect(TokenKind::RBrace)?.span;
                            break;
                        }
                    }
                    let path = segments.join(".");
                    return Ok(vec![Item::Import {
                        is_pub,
                        path,
                        alias: None,
                        kind: Some(ImportKind::Selective { segments, names }),
                        span: start.merge(end),
                    }]);
                }
                let (seg, sspan) = match self.peek().kind {
                    TokenKind::Assert => {
                        let sp = self.bump().span;
                        ("assert".to_string(), sp)
                    }
                    TokenKind::Type => {
                        let sp = self.bump().span;
                        ("type".to_string(), sp)
                    }
                    TokenKind::Match => {
                        let sp = self.bump().span;
                        ("match".to_string(), sp)
                    }
                    _ => self.expect_ident()?,
                };
                segments.push(seg);
                end = sspan;
            }
            let alias = if self.peek().kind == TokenKind::As {
                self.bump();
                let (a, aspan) = self.expect_ident()?;
                end = aspan;
                Some(a)
            } else {
                None
            };
            let path = segments.join(".");
            return Ok(vec![Item::Import {
                is_pub,
                path,
                alias,
                kind: Some(ImportKind::Package(segments)),
                span: start.merge(end),
            }]);
        }
        if self.peek().kind == TokenKind::Comptime
            && self.peek_ahead_non_nl(1).kind == TokenKind::LBrace
        {
            if let Some(ea) = attrs.iter().find(|a| a.name == "embed") {
                return Err(ParseError {
                    message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not `comptime` block)".into(),
                    span: ea.span,
                });
            }
            self.bump();
            let blk = self.parse_block()?;
            return Ok(vec![Item::ComptimeBlock(blk)]);
        }
        let (is_pub, is_pub_pkg) = self.parse_visibility()?;
        self.skip_newlines();
        // Top-level macro invocation: `name!(arg1, arg2)` (checked before contextual keywords)
        if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_ahead_non_nl(1).kind == TokenKind::Bang
        {
            if let Some(ea) = attrs.iter().find(|a| a.name == "embed") {
                return Err(ParseError {
                    message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not macro invocation)".into(),
                    span: ea.span,
                });
            }
            let (mname, start) = self.expect_ident()?;
            self.expect(TokenKind::Bang)?;
            self.expect(TokenKind::LParen)?;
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
            return Ok(vec![Item::MacroCall {
                name: mname,
                args,
                span: start.merge(end),
            }]);
        }
        if let TokenKind::Ident(ref kw) = self.peek().kind.clone() {
            if kw == "macro" {
                let start = self.bump().span;
                let (mname, _) = self.expect_ident()?;
                self.expect(TokenKind::LParen)?;
                let mut params = Vec::new();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RParen {
                        self.bump();
                        break;
                    }
                    let (p, _) = self.expect_ident()?;
                    params.push(p);
                    if !self.eat(&TokenKind::Comma) {
                        self.expect(TokenKind::RParen)?;
                        break;
                    }
                }
                self.skip_newlines();
                let blk = self.parse_block()?;
                let bspan = blk.span;
                let body = Expr {
                    kind: ExprKind::Block(blk),
                    span: bspan,
                 id: Default::default() };
                let span = start.merge(body.span);
                return Ok(vec![Item::Macro(MacroDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg,
                    name: mname,
                    params,
                    body,
                    span,
                })]);
            }
            if kw == "attr" {
                let start = self.bump().span;
                let (aname, name_span) = self.expect_ident()?;
                let mut params = Vec::new();
                let mut end = name_span;
                if self.eat(&TokenKind::LParen) {
                    loop {
                        self.skip_newlines();
                        if self.peek().kind == TokenKind::RParen {
                            end = self.bump().span;
                            break;
                        }
                        if self.peek().kind == TokenKind::DotDotDot {
                            let dspan = self.bump().span;
                            let (pname, pty) = if matches!(self.peek().kind, TokenKind::Ident(_)) {
                                let (n, _) = self.expect_ident()?;
                                let t = if self.peek().kind != TokenKind::Comma
                                    && self.peek().kind != TokenKind::RParen
                                {
                                    self.parse_type_expr()?
                                } else {
                                    TypeExpr::Named {
                                        name: "Any".into(),
                                        version: None,
                                        args: Vec::new(),
                                        span: dspan,
                                    }
                                };
                                (n, t)
                            } else {
                                (
                                    "args".into(),
                                    TypeExpr::Named {
                                        name: "Any".into(),
                                        version: None,
                                        args: Vec::new(),
                                        span: dspan,
                                    },
                                )
                            };
                            params.push(ParamDecl {
                                is_inout: false,
                                is_comptime: false,
                                is_variadic: true,
                                name: pname,
                                ty: pty,
                                predicate: None,
                                default: None,
                                span: dspan,
                            });
                            let _ = self.eat(&TokenKind::Comma);
                            end = self.expect(TokenKind::RParen)?.span;
                            break;
                        }
                        let (pname, pstart) = self.expect_ident()?;
                        let pty = self.parse_type_expr()?;
                        let pspan = pstart;
                        params.push(ParamDecl {
                            is_inout: false,
                            is_comptime: false,
                            is_variadic: false,
                            name: pname,
                            ty: pty,
                            predicate: None,
                            default: None,
                            span: pspan,
                        });
                        if !self.eat(&TokenKind::Comma) {
                            end = self.expect(TokenKind::RParen)?.span;
                            break;
                        }
                    }
                }
                return Ok(vec![Item::AttrDecl(AttrDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg,
                    name: aname,
                    canonical_name: None,
                    params,
                    span: start.merge(end),
                })]);
            }
        }
        let linear_attr_span = attrs.iter().find(|a| a.name == "linear").map(|a| a.span);
        let mut items = match self.peek().kind {
            TokenKind::Type => {
                vec![Item::TypeAlias(self.parse_type_alias(attrs, is_pub, false)?)]
            }
            TokenKind::Ident(ref s) if s == "alias" && self.is_contextual_alias_decl() => {
                vec![Item::TypeAlias(self.parse_type_alias(attrs, is_pub, true)?)]
            }
            TokenKind::Record => vec![self.parse_record_or_bitfield(attrs, is_pub)?],
            TokenKind::Enum => vec![Item::Enum(self.parse_enum(attrs, is_pub)?)],
            TokenKind::Union => vec![Item::Union(self.parse_union(attrs, is_pub)?)],
            TokenKind::Const => vec![Item::Const(self.parse_const(attrs, is_pub)?)],
            TokenKind::Var => vec![Item::Const(self.parse_static_var(attrs, is_pub)?)],
            TokenKind::Extern => self.parse_extern(attrs, is_pub)?,
            TokenKind::Trait => vec![Item::Interface(self.parse_interface(attrs, is_pub)?)],
            TokenKind::Impl => vec![Item::Impl(self.parse_impl(attrs)?)],
            TokenKind::Pure
            | TokenKind::Async
            | TokenKind::Unsafe
            | TokenKind::Comptime
            | TokenKind::Fn => vec![Item::Fn(self.parse_fn(attrs, is_pub)?)],
            TokenKind::Ident(ref s)
                if (s == "ghost" || s == "proof")
                    && matches!(
                        self.peek_ahead_non_nl(1).kind,
                        TokenKind::Pure
                            | TokenKind::Async
                            | TokenKind::Unsafe
                            | TokenKind::Comptime
                            | TokenKind::Fn
                    ) =>
            {
                vec![Item::Fn(self.parse_fn(attrs, is_pub)?)]
            }
            TokenKind::Ident(ref s)
                if s == "ghost" && self.peek_ahead_non_nl(1).kind == TokenKind::Record =>
            {
                self.bump();
                let mut rec = self.parse_record(attrs, is_pub)?;
                rec.is_ghost = true;
                vec![Item::Record(rec)]
            }
            TokenKind::Ident(ref s)
                if (s == "linear"
                    && (self.peek_ahead_non_nl(1).kind == TokenKind::Record
                        || (matches!(
                            &self.peek_ahead_non_nl(1).kind,
                            TokenKind::Ident(s2) if s2 == "ghost"
                        ) && self.peek_ahead_non_nl(2).kind == TokenKind::Record)))
                    || (s == "ghost"
                        && matches!(
                            &self.peek_ahead_non_nl(1).kind,
                            TokenKind::Ident(s2) if s2 == "linear"
                        )
                        && self.peek_ahead_non_nl(2).kind == TokenKind::Record) =>
            {
                return Err(ParseError {
                    message: "`linear record` has been replaced by the `@linear` declaration attribute (D-62: write `@linear pub record ...` or `@linear pub ghost record ...`)".into(),
                    span: self.peek().span,
                });
            }
            TokenKind::Ident(ref s)
                if s == "interface"
                    && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_)) =>
            {
                return Err(ParseError {
                    message: "unknown item keyword 'interface'; Taut uses 'trait' (and 'dyn Trait' for dynamic dispatch)".into(),
                    span: self.peek().span,
                });
            }
            _ => {
                return Err(ParseError {
                    message: format!("unexpected token at top-level: {:?}", self.peek().kind),
                    span: self.peek().span,
                });
            }
        };
        if let Some(lspan) = linear_attr_span {
            if !items.iter().all(|it| matches!(it, Item::Record(_))) {
                return Err(ParseError {
                    message: "`@linear` can only be applied to `record` declarations (D-62)".into(),
                    span: lspan,
                });
            }
        }
        if is_pub_pkg {
            for it in &mut items {
                it.set_pub_pkg(true);
            }
        }
        Ok(items)
    }

    pub(super) fn parse_visibility(&mut self) -> Result<(bool, bool), ParseError> {
        if !self.eat(&TokenKind::Pub) {
            return Ok((false, false));
        }
        if self.peek().kind == TokenKind::LParen {
            self.bump();
            let (scope, sp) = self.expect_ident()?;
            if scope != "pkg" {
                return Err(ParseError {
                    message: format!(
                        "unsupported visibility qualifier `pub({})`; only `pub(pkg)` is supported",
                        scope
                    ),
                    span: sp,
                });
            }
            self.expect(TokenKind::RParen)?;
            return Ok((false, true));
        }
        Ok((true, false))
    }

    pub(super) fn parse_extern(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<Vec<Item>, ParseError> {
        if let Some(ea) = attrs.iter().find(|a| a.name == "embed") {
            return Err(ParseError {
                message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not `extern`)".into(),
                span: ea.span,
            });
        }
        let start = self.expect(TokenKind::Extern)?.span;
        let abi = match self.peek().kind.clone() {
            TokenKind::Str(s) => {
                self.bump();
                s
            }
            _ => "C".to_string(),
        };
        let block_link = crate::layout::extract_link_libs(&attrs).into_iter().next();
        self.skip_newlines();
        if self.peek().kind == TokenKind::LBrace {
            self.bump();
            let mut out = Vec::new();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBrace {
                    self.bump();
                    return Ok(out);
                }
                let mut fattrs = attrs.clone();
                fattrs.extend(self.parse_attrs()?);
                self.skip_newlines();
                let (fpub_local, fpub_pkg) = self.parse_visibility()?;
                let fpub = fpub_local || is_pub;
                let mut ef = self.parse_extern_fn_sig(fattrs, fpub, &abi, block_link.clone(), start)?;
                ef.is_pub_pkg = fpub_pkg;
                out.push(Item::ExternFn(ef));
                self.eat_sep();
            }
        } else {
            let ef = self.parse_extern_fn_sig(attrs, is_pub, &abi, block_link, start)?;
            Ok(vec![Item::ExternFn(ef)])
        }
    }

    pub(super) fn parse_extern_fn_sig(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
        abi: &str,
        default_link: Option<String>,
        start: Span,
    ) -> Result<ExternFnDecl, ParseError> {
        let _ = self.eat(&TokenKind::Unsafe);
        let fstart = self.expect(TokenKind::Fn)?.span;
        let (name, _nspan) = self.expect_ident()?;
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        let mut is_variadic = false;
        let mut end;
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                end = self.bump().span;
                break;
            }
            if self.peek().kind == TokenKind::DotDotDot {
                self.bump();
                is_variadic = true;
                end = self.expect(TokenKind::RParen)?.span;
                break;
            }
            let pstart = self.peek().span;
            let is_inout = self.eat(&TokenKind::Inout);
            let (pname, pspan) = self.expect_ident()?;
            let pty = self.parse_type_expr()?;
            params.push(ParamDecl {
                is_inout,
                is_comptime: false,
                is_variadic: false,
                name: pname,
                ty: pty,
                predicate: None,
                default: None,
                span: pstart.merge(pspan),
            });
            if !self.eat(&TokenKind::Comma) {
                end = self.expect(TokenKind::RParen)?.span;
                break;
            }
        }
        let ret_ty = if matches!(
            self.peek().kind,
            TokenKind::Ident(_) | TokenKind::LParen | TokenKind::LBracket | TokenKind::Fn | TokenKind::Pure
        ) {
            let saved_ret = self.in_fn_ret_ty;
            self.in_fn_ret_ty = true;
            let r = self.parse_type_expr()?;
            self.in_fn_ret_ty = saved_ret;
            end = match &r {
                TypeExpr::Named { span, .. }
                | TypeExpr::Dyn { span, .. }
                | TypeExpr::Tuple(_, span)
                | TypeExpr::Fn { span, .. }
                | TypeExpr::Array { span, .. } => *span,
            };
            Some(r)
        } else {
            None
        };
        let link_lib = crate::layout::extract_link_libs(&attrs)
            .into_iter()
            .next()
            .or(default_link);
        Ok(ExternFnDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            abi: abi.to_string(),
            name,
            c_symbol: None,
            params,
            ret_ty,
            is_variadic,
            link_lib,
            span: start.merge(fstart).merge(end),
        })
    }

    pub(super) fn parse_record_or_bitfield(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
    ) -> Result<Item, ParseError> {
        if let Some(bf_attr) = attrs.iter().find(|a| a.name == "bitfield") {
            return Err(ParseError {
                message: "`@bitfield(...)` has been replaced by C-style `: N` bit-width fields on `record` (use `@ffi.repr(UInt16)` for register-packed bitfields or `@ffi.repr(C)` for mixed structs)".into(),
                span: bf_attr.span,
            });
        }
        let rec = self.parse_record(attrs, is_pub)?;
        for f in &rec.fields {
            if let Some(ba) = f.attrs.iter().find(|a| a.name == "bits") {
                return Err(ParseError {
                    message: format!(
                        "`@bits(...)` on field `{}` has been replaced by C-style `field Type : N` syntax",
                        f.name
                    ),
                    span: ba.span,
                });
            }
            if let Some(bw) = f.bit_width {
                if matches!(&f.ty, TypeExpr::Named { name, .. } if name == "Bool") && bw != 1 {
                    return Err(ParseError {
                        message: format!(
                            "`Bool` bitfield `{}` must have width `: 1` (got `: {}`)",
                            f.name, bw
                        ),
                        span: f.span,
                    });
                }
            }
        }
        let explicit_int_repr = crate::layout::explicit_int_repr_attr(&rec.attrs);
        let has_any_bf = rec.fields.iter().any(|f| !f.is_ghost && f.bit_width.is_some());
        let all_bf = !rec.fields.is_empty()
            && rec.fields.iter().all(|f| !f.is_ghost && f.bit_width.is_some());
        if explicit_int_repr.is_some() || (all_bf && !crate::layout::has_repr_c(&rec.attrs)) {
            if !has_any_bf || !all_bf {
                return Err(ParseError {
                    message: format!(
                        "register-packed bitfield record `{}` with `@ffi.repr(...)` requires `: N` bit-width on every field",
                        rec.name
                    ),
                    span: rec.span,
                });
            }
            let total_bits: u32 = rec.fields.iter().filter_map(|f| f.bit_width).sum();
            let backing_ty = explicit_int_repr.unwrap_or_else(|| {
                let bname = if total_bits <= 8 {
                    "UInt8"
                } else if total_bits <= 16 {
                    "UInt16"
                } else if total_bits <= 32 {
                    "UInt32"
                } else {
                    "UInt64"
                };
                TypeExpr::Named {
                    name: bname.into(),
                    version: None,
                    args: Vec::new(),
                    span: rec.span,
                }
            });
            for f in &rec.fields {
                if let Some(ea) = f.attrs.iter().find(|a| a.name == "embed") {
                    return Err(ParseError {
                        message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not packed bitfield field)".into(),
                        span: ea.span,
                    });
                }
            }
            let fields = rec
                .fields
                .into_iter()
                .map(|f| BitfieldFieldDecl {
                    name: f.name,
                    ty: Some(f.ty),
                    bits: f.bit_width.unwrap(),
                    predicate: f.predicate,
                    default: f.default,
                    span: f.span,
                })
                .collect();
            return Ok(Item::Bitfield(BitfieldDecl {
                attrs: rec.attrs,
                is_pub: rec.is_pub,
                is_pub_pkg: rec.is_pub_pkg,
                name: rec.name,
                backing_ty,
                fields,
                span: rec.span,
            }));
        }
        Ok(Item::Record(rec))
    }

    pub(super) fn parse_union(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<UnionDecl, ParseError> {
        let start = self.expect(TokenKind::Union)?.span;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok(UnionDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg: false,
                    name,
                    fields,
                    span: start.merge(end),
                });
            }
            let fattrs = self.parse_attrs()?;
            fields.push(self.parse_field(fattrs)?);
            self.eat_sep();
        }
    }

    pub(super) fn parse_const(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<ConstDecl, ParseError> {
        let start = self.expect(TokenKind::Const)?.span;
        let (name, _) = self.parse_decl_name(false)?;
        let ty = self.parse_type_expr()?;
        let has_embed = attrs.iter().any(|a| a.name == "embed");
        let (value, end) = if has_embed {
            if self.peek().kind == TokenKind::Eq {
                return Err(ParseError {
                    message: "`@embed` const declarations cannot have an explicit `= ...` initializer; remove `= ...` so the embedded asset supplies the value".into(),
                    span: self.peek().span,
                });
            }
            let ty_sp = ty.span();
            (
                Expr {
                    kind: ExprKind::Ident("__taut_unresolved_embed".into()),
                    span: ty_sp,
                    id: Default::default(),
                },
                ty_sp,
            )
        } else {
            self.expect(TokenKind::Eq)?;
            let value = self.parse_expr()?;
            let end = value.span;
            (value, end)
        };
        Ok(ConstDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            storage: StaticStorage::Const,
            name,
            ty,
            value,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_static_var(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<ConstDecl, ParseError> {
        let start = self.expect(TokenKind::Var)?.span;
        if attrs.iter().any(|a| a.name == "embed") {
            return Err(ParseError {
                message: "`@embed` is only supported on immutable `const` declarations (not mutable `var`)".into(),
                span: start,
            });
        }
        let is_global = attrs.iter().any(|a| a.name == "static_global");
        let is_tls = attrs.iter().any(|a| a.name == "thread_local");
        if !is_global && !is_tls {
            return Err(ParseError {
                message: "top-level `var` requires `@static_global` or `@thread_local` attribute (restricted to scalar/pointer runtime storage)".into(),
                span: start,
            });
        }
        if is_global && is_tls {
            return Err(ParseError {
                message: "`@static_global` and `@thread_local` are mutually exclusive".into(),
                span: start,
            });
        }
        let storage = if is_tls {
            StaticStorage::ThreadLocal
        } else {
            StaticStorage::StaticGlobal
        };
        let (name, _) = self.parse_decl_name(false)?;
        let ty = self.parse_type_expr()?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        let end = value.span;
        Ok(ConstDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            storage,
            name,
            ty,
            value,
            span: start.merge(end),
        })
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn parse_type_params_with_bounds(
        &mut self,
    ) -> Result<(Vec<String>, BTreeMap<String, Vec<String>>, BTreeMap<String, Expr>), ParseError> {
        let (params, bounds, _, _, where_preds) = self.parse_type_params_full()?;
        Ok((params, bounds, where_preds))
    }

    /// Parses generic/const/variadic/default type parameter lists:
    /// `[T, K Hash + Eq, R Int where R > 0, ...Shape Int, DType = Float32]`
    #[allow(clippy::type_complexity)]
    pub(super) fn parse_type_params_full(
        &mut self,
    ) -> Result<
        (
            Vec<String>,
            BTreeMap<String, Vec<String>>,
            BTreeMap<String, TypeExpr>,
            Option<String>,
            BTreeMap<String, Expr>,
        ),
        ParseError,
    > {
        let mut params = Vec::new();
        let mut bounds: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut defaults: BTreeMap<String, TypeExpr> = BTreeMap::new();
        let mut where_preds: BTreeMap<String, Expr> = BTreeMap::new();
        let mut variadic_param: Option<String> = None;
        if self.peek().kind == TokenKind::LBracket {
            self.bump();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBracket {
                    self.bump();
                    break;
                }
                let is_comptime = self.eat(&TokenKind::Comptime) || self.eat(&TokenKind::Const);
                let is_variadic = self.eat(&TokenKind::DotDotDot);
                // Effect polymorphism parameter: `effect E` (ADR-0001 D04)
                if !is_variadic && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "effect") {
                    self.bump();
                    let (ename, _) = self.expect_ident()?;
                    bounds.insert(ename, vec!["__effect__".into()]);
                    if !self.eat(&TokenKind::Comma) {
                        self.expect(TokenKind::RBracket)?;
                        break;
                    }
                    continue;
                }
                let (name, _) = self.expect_ident()?;
                if is_variadic {
                    variadic_param = Some(name.clone());
                }
                // Optional bound(s) e.g. `T Tool` or `K Hash + Eq` or `R Int` or `...Shape Int`
                if !matches!(
                    self.peek_non_nl().kind,
                    TokenKind::Comma | TokenKind::RBracket | TokenKind::Eq | TokenKind::Where
                ) {
                    let first_bound = self.parse_type_expr()?;
                    if !is_comptime && !is_variadic {
                        let mut bvec = vec![first_bound.display_name()];
                        while self.eat(&TokenKind::Plus) {
                            let next_b = self.parse_type_expr()?;
                            bvec.push(next_b.display_name());
                        }
                        bounds.insert(name.clone(), bvec);
                    }
                }
                if self.eat(&TokenKind::Where) {
                    let pred = self.parse_expr()?;
                    where_preds.insert(name.clone(), pred);
                }
                // Optional default type parameter: `DType = Float32`
                if self.eat(&TokenKind::Eq) {
                    let def_ty = self.parse_type_expr()?;
                    defaults.insert(name.clone(), def_ty);
                }
                params.push(name);
                if !self.eat(&TokenKind::Comma) {
                    self.expect(TokenKind::RBracket)?;
                    break;
                }
            }
        }
        Ok((params, bounds, defaults, variadic_param, where_preds))
    }

    pub(super) fn parse_interface(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
    ) -> Result<InterfaceDecl, ParseError> {
        let start = self.expect(TokenKind::Trait)?.span;
        let (name, _) = self.expect_ident()?;
        let (type_params, type_param_bounds, type_param_where) = self.parse_type_params_with_bounds()?;
        let mut supertraits = Vec::new();
        if self.eat(&TokenKind::Colon) {
            supertraits.push(self.parse_type_expr()?);
            while self.eat(&TokenKind::Plus) {
                supertraits.push(self.parse_type_expr()?);
            }
        }
        self.expect(TokenKind::LBrace)?;
        let mut assoc_types = Vec::new();
        let mut methods = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok(InterfaceDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg: false,
                    name,
                    type_params,
                    type_param_bounds,
                    type_param_where,
                    supertraits,
                    assoc_types,
                    methods,
                    span: start.merge(end),
                });
            }
            let mattrs = self.parse_attrs()?;
            self.skip_newlines();
            if self.peek().kind == TokenKind::Type {
                if let Some(ea) = mattrs.iter().find(|a| a.name == "embed") {
                    return Err(ParseError {
                        message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not trait associated `type`)".into(),
                        span: ea.span,
                    });
                }
                self.bump();
                let (aname, _) = self.expect_ident()?;
                assoc_types.push(aname);
                self.eat_sep();
                continue;
            }
            let _mpub = self.eat(&TokenKind::Pub);
            let mstart = self.peek().span;
            let mut is_pure = false;
            let mut is_async = false;
            loop {
                self.skip_newlines();
                match self.peek().kind {
                    TokenKind::Pure => {
                        self.bump();
                        is_pure = true;
                    }
                    TokenKind::Async => {
                        self.bump();
                        is_async = true;
                    }
                    _ => break,
                }
            }
            self.expect(TokenKind::Fn)?;
            let (mname, mname_span) = self.expect_ident()?;
            let (mtype_params, mtype_param_bounds, mtype_param_where) = self.parse_type_params_with_bounds()?;
            let params = self.parse_params()?;
            // Return type on the same line before newline/brace/requires/ensures
            let ret_ty = if !matches!(
                self.peek().kind,
                TokenKind::Newline
                    | TokenKind::Semi
                    | TokenKind::LBrace
                    | TokenKind::RBrace
            ) && !self.is_kw("requires")
                && !self.is_kw("ensures")
            {
                let saved_ret = self.in_fn_ret_ty;
                self.in_fn_ret_ty = true;
                let r = self.parse_type_expr();
                self.in_fn_ret_ty = saved_ret;
                Some(r?)
            } else {
                None
            };
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            loop {
                let saved = self.pos;
                self.skip_newlines();
                if self.is_kw("requires") {
                    self.bump();
                    requires.push(self.parse_expr()?);
                } else if self.is_kw("ensures") {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                } else {
                    self.pos = saved;
                    break;
                }
            }
            let saved_b = self.pos;
            self.skip_newlines();
            let default_body = if self.peek().kind == TokenKind::LBrace {
                Some(self.parse_block()?)
            } else {
                self.pos = saved_b;
                None
            };
            let mend = default_body
                .as_ref()
                .map(|b| b.span)
                .unwrap_or(mname_span);
            methods.push(InterfaceMethodDecl {
                attrs: mattrs,
                is_pure,
                is_async,
                name: mname,
                type_params: mtype_params,
                type_param_bounds: mtype_param_bounds,
                type_param_where: mtype_param_where,
                params,
                ret_ty,
                requires,
                ensures,
                default_body,
                span: mstart.merge(mend),
            });
            self.eat_sep();
        }
    }

    pub(super) fn parse_impl(&mut self, attrs: Vec<Attr>) -> Result<ImplDecl, ParseError> {
        let start = self.expect(TokenKind::Impl)?.span;
        let (type_params, type_param_bounds, type_param_where) = self.parse_type_params_with_bounds()?;
        let first_ty = self.parse_type_expr()?;
        let (interface, target_ty) = if self.eat(&TokenKind::For) {
            let target = self.parse_type_expr()?;
            (Some(first_ty), target)
        } else {
            (None, first_ty)
        };
        self.expect(TokenKind::LBrace)?;
        let mut assoc_bindings = Vec::new();
        let mut methods = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok(ImplDecl {
                    attrs,
                    type_params,
                    type_param_bounds,
                    type_param_where,
                    interface,
                    target_ty,
                    assoc_bindings,
                    methods,
                    span: start.merge(end),
                });
            }
            let mattrs = self.parse_attrs()?;
            self.skip_newlines();
            if self.peek().kind == TokenKind::Type {
                if let Some(ea) = mattrs.iter().find(|a| a.name == "embed") {
                    return Err(ParseError {
                        message: "error[E0872]: `@embed` is only supported on immutable `const` declarations (not impl associated `type`)".into(),
                        span: ea.span,
                    });
                }
                self.bump();
                let (aname, _) = self.expect_ident()?;
                self.expect(TokenKind::Eq)?;
                let aty = self.parse_type_expr()?;
                assoc_bindings.push((aname, aty));
                self.eat_sep();
                continue;
            }
            let (mpub, mpub_pkg) = self.parse_visibility()?;
            let mut m = self.parse_fn(mattrs, mpub)?;
            m.is_pub_pkg = mpub_pkg;
            methods.push(m);
            self.eat_sep();
        }
    }

    /// Returns `true` when positioned at contextual `alias <Ident>[...] = ...` in item position.
    /// Carefully requires `<Ident>` (or `unquote_ident(...)` inside `quote items`) followed by
    /// `=` or `[` so `alias` remains a 100% ordinary identifier everywhere else.
    pub(super) fn is_contextual_alias_decl(&self) -> bool {
        if !matches!(&self.peek().kind, TokenKind::Ident(s) if s == "alias") {
            return false;
        }
        let t1 = self.peek_ahead_non_nl(1);
        match &t1.kind {
            TokenKind::Ident(s) if self.quote_items_depth > 0 && s == "unquote_ident" => {
                if self.peek_ahead_non_nl(2).kind == TokenKind::LParen {
                    // Find matching `)` and check next non-NL token is `=` or `[`.
                    let mut depth = 0usize;
                    let mut k = 2usize;
                    loop {
                        match self.peek_ahead_non_nl(k).kind {
                            TokenKind::LParen => depth += 1,
                            TokenKind::RParen => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    return matches!(
                                        self.peek_ahead_non_nl(k + 1).kind,
                                        TokenKind::Eq | TokenKind::LBracket
                                    );
                                }
                            }
                            TokenKind::Eof => return false,
                            _ => {}
                        }
                        k += 1;
                    }
                }
                matches!(
                    self.peek_ahead_non_nl(2).kind,
                    TokenKind::Eq | TokenKind::LBracket
                )
            }
            TokenKind::Ident(_) => matches!(
                self.peek_ahead_non_nl(2).kind,
                TokenKind::Eq | TokenKind::LBracket
            ),
            _ => false,
        }
    }

    pub(super) fn parse_type_alias(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
        is_alias_kw: bool,
    ) -> Result<TypeAliasDecl, ParseError> {
        let start = if is_alias_kw {
            let tok = self.bump();
            debug_assert!(matches!(&tok.kind, TokenKind::Ident(s) if s == "alias"));
            tok.span
        } else {
            self.expect(TokenKind::Type)?.span
        };
        let (name, _) = self.parse_decl_name(false)?;
        let (type_params, type_param_bounds, type_param_defaults, variadic_param, type_param_where) = self.parse_type_params_full()?;
        self.expect(TokenKind::Eq)?;
        let base = self.parse_type_expr()?;
        let predicate = if self.peek().kind == TokenKind::Where
            || (self.peek_non_nl().kind == TokenKind::Where
                && self.peek_ahead_non_nl(0).kind == TokenKind::Where)
        {
            if self.eat(&TokenKind::Where) {
                Some(self.parse_expr()?)
            } else {
                None
            }
        } else {
            None
        };
        let end = predicate
            .as_ref()
            .map(|e| e.span)
            .unwrap_or(self.peek().span);
        let is_distinct = !is_alias_kw;
        Ok(TypeAliasDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            is_distinct,
            name,
            type_params,
            type_param_bounds,
            type_param_defaults,
            type_param_where,
            variadic_param,
            base,
            predicate,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_record(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<RecordDecl, ParseError> {
        let start = self.expect(TokenKind::Record)?.span;
        let (name, _) = self.parse_decl_name(false)?;
        let (type_params, type_param_bounds, type_param_defaults, _, type_param_where) = self.parse_type_params_full()?;
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut where_clauses = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let mut end = self.bump().span;
                while self.peek_non_nl().kind == TokenKind::Where {
                    self.skip_newlines();
                    self.bump();
                    let wexpr = self.parse_expr()?;
                    end = wexpr.span;
                    where_clauses.push(wexpr);
                }
                let is_linear = attrs.iter().any(|a| a.name == "linear");
                return Ok(RecordDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg: false,
                    is_ghost: false,
                    is_linear,
                    name,
                    type_params,
                    type_param_bounds,
                    type_param_defaults,
                    type_param_where,
                    fields,
                    where_clauses,
                    span: start.merge(end),
                });
            }
            if self.peek().kind == TokenKind::Where {
                self.bump();
                where_clauses.push(self.parse_expr()?);
                self.eat_sep();
                continue;
            }
            let f_attrs = self.parse_attrs()?;
            self.skip_newlines();
            fields.push(self.parse_field_ext(f_attrs, true, true)?);
            self.eat_sep();
        }
    }

    pub(super) fn parse_field(&mut self, attrs: Vec<Attr>) -> Result<FieldDecl, ParseError> {
        self.parse_field_ext(attrs, false, false)
    }

    pub(super) fn parse_field_ext(
        &mut self,
        attrs: Vec<Attr>,
        allow_pub: bool,
        allow_ghost: bool,
    ) -> Result<FieldDecl, ParseError> {
        if let Some(ga) = attrs.iter().find(|a| a.name == "ghost") {
            return Err(ParseError {
                message: "`@ghost` has been replaced by the `ghost` keyword (write `ghost field Type`)".into(),
                span: ga.span,
            });
        }
        let pub_start = if allow_pub && self.peek().kind == TokenKind::Pub {
            Some(self.bump().span)
        } else {
            None
        };
        let is_pub = pub_start.is_some();
        let mut is_ghost = false;
        let ghost_start = if allow_ghost
            && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ghost")
            && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_) | TokenKind::Pub)
            && (self.peek_ahead_non_nl(1).kind == TokenKind::Pub
                || matches!(
                    self.tokens.get(self.pos + 2).map(|t| &t.kind),
                    Some(
                        TokenKind::Ident(_)
                            | TokenKind::LParen
                            | TokenKind::LBracket
                            | TokenKind::Fn
                            | TokenKind::Dyn
                    )
                ))
        {
            is_ghost = true;
            let gs = self.bump().span;
            if self.peek().kind == TokenKind::Pub {
                return Err(ParseError {
                    message: "write `pub ghost <field>` (`pub` precedes `ghost` per D-67)".into(),
                    span: self.peek().span,
                });
            }
            Some(gs)
        } else {
            None
        };
        let (name, nstart) = self.expect_ident()?;
        let start = pub_start.or(ghost_start).unwrap_or(nstart);
        let ty = self.parse_type_expr()?;
        let mut bit_end = start;
        let bit_width = if self.peek().kind == TokenKind::Colon {
            let cspan = self.bump().span;
            match self.peek().kind {
                TokenKind::Int(n) if n > 0 && n <= 64 => {
                    bit_end = self.bump().span;
                    Some(n as u32)
                }
                _ => {
                    return Err(ParseError {
                        message: format!(
                            "bitfield width on field `{}` expects an integer in 1..=64",
                            name
                        ),
                        span: cspan,
                    });
                }
            }
        } else {
            None
        };
        // Accept `where <pred>` and `= <default>` in either order
        let mut predicate = None;
        let mut default = None;
        for _ in 0..2 {
            if predicate.is_none() && self.peek().kind == TokenKind::Where {
                self.bump();
                predicate = Some(self.parse_expr()?);
            } else if default.is_none() && self.peek().kind == TokenKind::Eq {
                self.bump();
                default = Some(self.parse_expr()?);
            } else {
                break;
            }
        }
        let end = default
            .as_ref()
            .map(|e| e.span)
            .or_else(|| predicate.as_ref().map(|e| e.span))
            .unwrap_or(bit_end);
        Ok(FieldDecl {
            attrs,
            is_pub,
            is_ghost,
            name,
            ty,
            bit_width,
            predicate,
            default,
            span: start.merge(end),
        })
    }

    pub(super) fn eat_sep(&mut self) {
        while matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semi | TokenKind::Comma
        ) {
            self.bump();
        }
    }

    pub(super) fn parse_enum(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<EnumDecl, ParseError> {
        let start = self.expect(TokenKind::Enum)?.span;
        let (name, _) = self.parse_decl_name(false)?;
        let (type_params, type_param_bounds, type_param_defaults, _, type_param_where) = self.parse_type_params_full()?;
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                let end = self.bump().span;
                return Ok(EnumDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg: false,
                    name,
                    type_params,
                    type_param_bounds,
                    type_param_defaults,
                    type_param_where,
                    variants,
                    span: start.merge(end),
                });
            }
            let (vname, vstart) = self.expect_ident()?;
            let mut fields = Vec::new();
            let mut has_named_fields = false;
            if self.peek().kind == TokenKind::LBrace {
                has_named_fields = true;
                self.bump();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBrace {
                        self.bump();
                        break;
                    }
                    let f_attrs = self.parse_attrs()?;
                    self.skip_newlines();
                    fields.push(self.parse_field_ext(f_attrs, true, false)?);
                    self.eat_sep();
                }
            } else if self.peek().kind == TokenKind::LParen {
                // Tuple-payload variant syntax: e.g. `JStr(Text)`, `JArr(List[JsonValue])`
                self.bump();
                let mut idx = 0usize;
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RParen {
                        self.bump();
                        break;
                    }
                    let fstart = self.peek().span;
                    let ty = self.parse_type_expr()?;
                    fields.push(FieldDecl {
                        attrs: Vec::new(),
                        is_pub: false,
                        is_ghost: false,
                        name: format!("_{}", idx),
                        ty,
                        bit_width: None,
                        predicate: None,
                        default: None,
                        span: fstart,
                    });
                    idx += 1;
                    if !self.eat(&TokenKind::Comma) {
                        self.expect(TokenKind::RParen)?;
                        break;
                    }
                }
            }
            let mut discriminant: Option<i64> = None;
            let mut disc_end: Option<Span> = None;
            if fields.is_empty() && self.eat(&TokenKind::Eq) {
                let neg = self.eat(&TokenKind::Minus);
                let tok = self.bump();
                match tok.kind {
                    TokenKind::Int(n) => {
                        let val = if neg {
                            n.checked_neg().ok_or_else(|| ParseError {
                                message: "integer overflow in enum variant discriminant".into(),
                                span: tok.span,
                            })?
                        } else {
                            n
                        };
                        discriminant = Some(val);
                        disc_end = Some(tok.span);
                    }
                    other => {
                        return Err(ParseError {
                            message: format!(
                                "expected integer literal discriminant after `=`, found {:?}",
                                other
                            ),
                            span: tok.span,
                        });
                    }
                }
            }
            let mut predicate: Option<Expr> = None;
            while self.peek_non_nl().kind == TokenKind::Where {
                self.eat(&TokenKind::Where);
                let w = self.parse_expr()?;
                predicate = Some(match predicate {
                    None => w,
                    Some(prev) => {
                        let span = prev.span.merge(w.span);
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(prev),
                                right: Box::new(w),
                            },
                            span,
                            id: Default::default(),
                        }
                    }
                });
            }
            let vend = predicate
                .as_ref()
                .map(|e| e.span)
                .or(disc_end)
                .unwrap_or(vstart);
            variants.push(VariantDecl {
                name: vname,
                fields,
                has_named_fields,
                predicate,
                discriminant,
                span: vstart.merge(vend),
            });
            self.eat_sep();
        }
    }

    pub(super) fn parse_fn(&mut self, mut attrs: Vec<Attr>, is_pub: bool) -> Result<FnDecl, ParseError> {
        let start = self.peek().span;
        if let Some(ga) = attrs.iter().find(|a| a.name == "ghost") {
            return Err(ParseError {
                message: "`@ghost` has been replaced by the `ghost` keyword (write `ghost pure fn ...`)".into(),
                span: ga.span,
            });
        }
        let is_lemma = attrs.iter().any(|a| a.name == "verify.lemma");
        let mut is_pure = is_lemma;
        let mut is_async = false;
        let is_test = attrs.iter().any(|a| a.name == "test");
        let mut is_unsafe = false;
        let mut is_comptime = false;
        let mut is_ghost = is_lemma;
        loop {
            self.skip_newlines();
            match &self.peek().kind {
                TokenKind::Pure => {
                    self.bump();
                    is_pure = true;
                }
                TokenKind::Async => {
                    self.bump();
                    is_async = true;
                }
                TokenKind::Unsafe => {
                    self.bump();
                    is_unsafe = true;
                }
                TokenKind::Comptime => {
                    self.bump();
                    is_comptime = true;
                }
                TokenKind::Ident(s) if s == "ghost" => {
                    self.bump();
                    is_ghost = true;
                }
                TokenKind::Ident(s) if s == "proof" => {
                    let pspan = self.bump().span;
                    is_ghost = true;
                    is_pure = true;
                    if !attrs.iter().any(|a| a.name == "proof.fn") {
                        attrs.push(Attr {
                            name: "proof.fn".into(),
                            source_name: None,
                            args: Vec::new(),
                            span: pspan,
                        });
                    }
                }
                _ => break,
            }
        }
        self.expect(TokenKind::Fn)?;
        let (name, _) = self.parse_decl_name(true)?;
        let (type_params, type_param_bounds, type_param_where) = self.parse_type_params_with_bounds()?;
        let params = self.parse_params()?;
        // Optional return type before `{`, `/`, `requires`, `ensures`, `decreases`
        let ret_ty = if !matches!(
            self.peek_non_nl().kind,
            TokenKind::LBrace | TokenKind::Slash
        ) && !self.is_kw_non_nl("requires")
            && !self.is_kw_non_nl("ensures")
            && !self.is_kw_non_nl("decreases")
        {
            let saved_ret = self.in_fn_ret_ty;
            self.in_fn_ret_ty = true;
            let r = self.parse_type_expr();
            self.in_fn_ret_ty = saved_ret;
            Some(r?)
        } else {
            None
        };
        let mut effects = Vec::new();
        if self.eat(&TokenKind::Slash) {
            loop {
                let (ename, _) = self.expect_ident()?;
                if ename == "io" && self.eat(&TokenKind::LBracket) {
                    if self.eat(&TokenKind::RBracket) {
                        effects.push("io[]".into());
                    } else {
                        loop {
                            let (cap, _) = self.expect_ident()?;
                            effects.push(format!("io[{}]", cap));
                            if !self.eat(&TokenKind::Comma) {
                                self.expect(TokenKind::RBracket)?;
                                break;
                            }
                        }
                    }
                } else {
                    effects.push(ename);
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut decreases = Vec::new();
        loop {
            self.skip_newlines();
            if self.is_kw("requires") {
                self.bump();
                requires.push(self.parse_expr()?);
            } else if self.is_kw("ensures") {
                self.bump();
                ensures.push(self.parse_expr()?);
            } else if self.is_kw("decreases") {
                self.bump();
                decreases.push(self.parse_expr_no_struct_lit()?);
                while self.eat(&TokenKind::Comma) {
                    decreases.push(self.parse_expr_no_struct_lit()?);
                }
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(FnDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            is_pure,
            is_async,
            is_test,
            is_unsafe,
            is_comptime,
            is_ghost,
            name,
            type_params,
            type_param_bounds,
            type_param_where,
            params,
            ret_ty,
            effects,
            requires,
            ensures,
            decreases,
            body,
            span,
        })
    }

    pub(super) fn parse_params(&mut self) -> Result<Vec<ParamDecl>, ParseError> {
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RParen {
                self.bump();
                break;
            }
            let pstart = self.peek().span;
            let is_inout = self.eat(&TokenKind::Inout);
            let is_comptime = self.eat(&TokenKind::Comptime);
            let is_variadic = self.eat(&TokenKind::DotDotDot);
            let (name, nspan) = self.expect_ident()?;
            if is_variadic && (is_inout || is_comptime || name == "self") {
                return Err(ParseError {
                    message: "variadic parameter cannot be `inout`, `comptime`, or `self`".into(),
                    span: pstart.merge(nspan),
                });
            }
            let ty = if name == "self"
                && matches!(self.peek_non_nl().kind, TokenKind::Comma | TokenKind::RParen)
            {
                TypeExpr::Named {
                    name: "Self".into(),
                    version: None,
                    args: Vec::new(),
                    span: nspan,
                }
            } else {
                self.parse_type_expr()?
            };
            let predicate = if self.peek().kind == TokenKind::Where {
                self.bump();
                Some(self.parse_expr()?)
            } else {
                None
            };
            let default = if self.peek().kind == TokenKind::Eq {
                self.bump();
                Some(self.parse_expr()?)
            } else {
                None
            };
            if is_variadic && default.is_some() {
                return Err(ParseError {
                    message: "variadic parameter cannot have a default value".into(),
                    span: pstart.merge(nspan),
                });
            }
            let pend = default
                .as_ref()
                .map(|e| e.span)
                .or_else(|| predicate.as_ref().map(|e| e.span))
                .unwrap_or(nspan);
            params.push(ParamDecl {
                is_inout,
                is_comptime,
                is_variadic,
                name,
                ty,
                predicate,
                default,
                span: pstart.merge(pend),
            });
            if !self.eat(&TokenKind::Comma) {
                self.expect(TokenKind::RParen)?;
                break;
            }
            if is_variadic {
                self.skip_newlines();
                if self.peek().kind != TokenKind::RParen {
                    return Err(ParseError {
                        message: "variadic parameter must be the last parameter".into(),
                        span: self.peek().span,
                    });
                }
            }
        }
        Ok(params)
    }

    pub(super) fn parse_type_expr(&mut self) -> Result<TypeExpr, ParseError> {
        self.enter_parse_depth()?;
        let res = self.parse_type_expr_inner();
        self.leave_parse_depth();
        res
    }

    fn parse_type_expr_inner(&mut self) -> Result<TypeExpr, ParseError> {
        self.skip_newlines();
        let is_pure_fn_ty = self.peek().kind == TokenKind::Pure
            && self.peek_ahead_non_nl(1).kind == TokenKind::Fn;
        if self.peek().kind == TokenKind::Fn || is_pure_fn_ty {
            let start = if is_pure_fn_ty {
                let sp = self.bump().span;
                self.expect(TokenKind::Fn)?;
                sp
            } else {
                self.bump().span
            };
            self.expect(TokenKind::LParen)?;
            let mut params = Vec::new();
            let mut param_names: Vec<Option<String>> = Vec::new();
            let mut param_inout: Vec<bool> = Vec::new();
            let mut end;
            let saved_in_ret = self.in_fn_ret_ty;
            self.in_fn_ret_ty = false;
            let params_res: Result<Span, ParseError> = (|| loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    break Ok(self.bump().span);
                }
                let is_io = self.eat(&TokenKind::Inout);
                let pname = if matches!(self.peek().kind, TokenKind::Ident(_)) {
                    let next_k = &self.peek_ahead_non_nl(1).kind;
                    let is_array_ty_after = if *next_k == TokenKind::LBracket {
                        // Distinguish `buf [UInt8; 4]` (array param type) from `Ptr[UInt8]` (generic type args).
                        let mut depth = 0usize;
                        let mut found_semi = false;
                        let mut k = 1usize;
                        while k < 128 {
                            match self.peek_ahead_non_nl(k).kind {
                                TokenKind::LBracket => depth += 1,
                                TokenKind::RBracket => {
                                    depth = depth.saturating_sub(1);
                                    if depth == 0 {
                                        break;
                                    }
                                }
                                TokenKind::Semi if depth == 1 => {
                                    found_semi = true;
                                    break;
                                }
                                TokenKind::Eof => break,
                                _ => {}
                            }
                            k += 1;
                        }
                        found_semi
                    } else {
                        false
                    };
                    let starts_type_after = is_array_ty_after
                        || matches!(
                            next_k,
                            TokenKind::Ident(_)
                                | TokenKind::Dyn
                                | TokenKind::LParen
                                | TokenKind::Fn
                        )
                        || (*next_k == TokenKind::Pure
                            && self.peek_ahead_non_nl(2).kind == TokenKind::Fn);
                    if starts_type_after {
                        let (nm, _) = self.expect_ident()?;
                        Some(nm)
                    } else {
                        None
                    }
                } else {
                    None
                };
                params.push(self.parse_type_expr()?);
                param_names.push(pname);
                param_inout.push(is_io);
                if !self.eat(&TokenKind::Comma) {
                    break Ok(self.expect(TokenKind::RParen)?.span);
                }
            })();
            self.in_fn_ret_ty = saved_in_ret;
            end = params_res?;
            let ret_starts_with_pure_fn = self.peek().kind == TokenKind::Pure
                && self.peek_ahead_non_nl(1).kind == TokenKind::Fn;
            let ret_is_contract_kw = matches!(
                &self.peek().kind,
                TokenKind::Ident(s) if s == "requires" || s == "ensures"
            );
            let ret = if !ret_is_contract_kw
                && (ret_starts_with_pure_fn
                    || matches!(
                        self.peek().kind,
                        TokenKind::Ident(_)
                            | TokenKind::Dyn
                            | TokenKind::LParen
                            | TokenKind::LBracket
                            | TokenKind::Fn
                    ))
            {
                let r = self.parse_type_expr()?;
                end = match &r {
                    TypeExpr::Named { span, .. }
                    | TypeExpr::Dyn { span, .. }
                    | TypeExpr::Tuple(_, span)
                    | TypeExpr::Fn { span, .. }
                    | TypeExpr::Array { span, .. } => *span,
                };
                Some(Box::new(r))
            } else {
                None
            };
            // Optional effect polymorphism clause on function type: `fn(T) U / E` or `fn(T) U / io[Fs, Net]`
            let mut effects = Vec::new();
            if self.eat(&TokenKind::Slash) {
                loop {
                    let (ename, espan) = self.expect_ident()?;
                    end = espan;
                    if ename == "io" && self.eat(&TokenKind::LBracket) {
                        if self.eat(&TokenKind::RBracket) {
                            effects.push("io[]".into());
                        } else {
                            loop {
                                let (cap, _cspan) = self.expect_ident()?;
                                effects.push(format!("io[{}]", cap));
                                if !self.eat(&TokenKind::Comma) {
                                    end = self.expect(TokenKind::RBracket)?.span;
                                    break;
                                }
                            }
                        }
                    } else {
                        effects.push(ename);
                    }
                    if !self.eat(&TokenKind::Plus) {
                        break;
                    }
                }
            }
            // Optional contract clauses on function types (`requires <expr>`, `ensures <expr>`)
            // when not in bare `fn ... RetTy` return-type position (where `requires`/`ensures`
            // belong to the enclosing `FnDecl`).
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            if !self.in_fn_ret_ty {
                loop {
                    let saved_c = self.pos;
                    if self.paren_depth > 0 {
                        self.skip_newlines();
                    }
                    if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "requires") {
                        self.bump();
                        let e = self.parse_expr_no_struct_lit()?;
                        end = e.span;
                        requires.push(e);
                    } else if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ensures") {
                        self.bump();
                        let e = self.parse_expr_no_struct_lit()?;
                        end = e.span;
                        ensures.push(e);
                    } else {
                        self.pos = saved_c;
                        break;
                    }
                }
            }
            let fc = FnTypeContract {
                is_pure: is_pure_fn_ty,
                param_names,
                param_inout,
                requires,
                ensures,
            };
            let contract = if fc.is_empty() {
                None
            } else {
                Some(Box::new(fc))
            };
            return Ok(TypeExpr::Fn {
                params,
                ret,
                effects,
                contract,
                span: start.merge(end),
            });
        }
        if self.peek().kind == TokenKind::LBracket {
            let start = self.bump().span;
            let elem = self.parse_type_expr()?;
            self.expect(TokenKind::Semi)?;
            let tok = self.bump();
            let len = match tok.kind {
                TokenKind::Int(n) if n >= 0 => n as usize,
                _ => {
                    return Err(ParseError {
                        message: format!("expected array length integer, found {:?}", tok.kind),
                        span: tok.span,
                    });
                }
            };
            let end = self.expect(TokenKind::RBracket)?.span;
            return Ok(TypeExpr::Array {
                elem: Box::new(elem),
                len,
                span: start.merge(end),
            });
        }
        if self.peek().kind == TokenKind::Dyn {
            let start = self.bump().span;
            let (mut interface, mut end) = self.expect_ident()?;
            while self.peek().kind == TokenKind::Dot {
                self.bump();
                let (part, pspan) = self.expect_ident()?;
                interface.push('.');
                interface.push_str(&part);
                end = pspan;
            }
            let mut args = Vec::new();
            if self.peek().kind == TokenKind::LBracket {
                self.bump();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBracket {
                        end = self.bump().span;
                        break;
                    }
                    args.push(self.parse_type_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        end = self.expect(TokenKind::RBracket)?.span;
                        break;
                    }
                }
            }
            return Ok(TypeExpr::Dyn {
                interface,
                args,
                span: start.merge(end),
            });
        }
        if self.peek().kind == TokenKind::LParen {
            let start = self.bump().span;
            let saved_in_ret = self.in_fn_ret_ty;
            self.in_fn_ret_ty = false;
            let mut elems = Vec::new();
            let mut had_comma = false;
            let end_res: Result<Span, ParseError> = (|| loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    break Ok(self.bump().span);
                }
                elems.push(self.parse_type_expr()?);
                if self.eat(&TokenKind::Comma) {
                    had_comma = true;
                } else {
                    break Ok(self.expect(TokenKind::RParen)?.span);
                }
            })();
            self.in_fn_ret_ty = saved_in_ret;
            let end = end_res?;
            if elems.len() == 1 && !had_comma {
                return Ok(elems.into_iter().next().unwrap());
            }
            return Ok(TypeExpr::Tuple(elems, start.merge(end)));
        }
        let (mut name, start) = self.expect_ident()?;
        let mut end = start;
        while self.peek().kind == TokenKind::Dot {
            self.bump();
            let (seg, sspan) = self.expect_ident()?;
            name.push('.');
            name.push_str(&seg);
            end = sspan;
        }
        let version = if self.peek().kind == TokenKind::At
            && !matches!(
                self.peek_ahead_non_nl(2).kind,
                TokenKind::Dot | TokenKind::LParen
            )
        {
            self.bump();
            let (v, vspan) = self.expect_ident()?;
            end = vspan;
            Some(v)
        } else {
            None
        };
        let mut args = Vec::new();
        if self.peek().kind == TokenKind::LBracket {
            self.bump();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBracket {
                    end = self.bump().span;
                    break;
                }
                if matches!(self.peek().kind, TokenKind::Ident(_))
                    && self.peek_ahead_non_nl(1).kind == TokenKind::Eq
                {
                    let (key, kspan) = self.expect_ident()?;
                    self.expect(TokenKind::Eq)?;
                    let val_ty = if let TokenKind::Int(n) = self.peek().kind {
                        let sp = self.bump().span;
                        TypeExpr::Named {
                            name: n.to_string(),
                            version: None,
                            args: Vec::new(),
                            span: sp,
                        }
                    } else {
                        self.parse_type_expr()?
                    };
                    let vspan = match &val_ty {
                        TypeExpr::Named { span, .. }
                        | TypeExpr::Dyn { span, .. }
                        | TypeExpr::Tuple(_, span)
                        | TypeExpr::Fn { span, .. }
                        | TypeExpr::Array { span, .. } => *span,
                    };
                    args.push(TypeExpr::named_arg(key, val_ty, kspan.merge(vspan)));
                } else if let TokenKind::Int(n) = self.peek().kind {
                    let sp = self.bump().span;
                    args.push(TypeExpr::Named {
                        name: n.to_string(),
                        version: None,
                        args: Vec::new(),
                        span: sp,
                    });
                } else if self.peek().kind == TokenKind::Minus
                    && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Int(_))
                {
                    let msp = self.bump().span;
                    let tok = self.bump();
                    let n = match tok.kind {
                        TokenKind::Int(v) => v,
                        _ => unreachable!(),
                    };
                    args.push(TypeExpr::Named {
                        name: format!("-{}", n),
                        version: None,
                        args: Vec::new(),
                        span: msp.merge(tok.span),
                    });
                } else {
                    args.push(self.parse_type_expr()?);
                }
                if !self.eat(&TokenKind::Comma) {
                    end = self.expect(TokenKind::RBracket)?.span;
                    break;
                }
            }
        }
        if name == "Array" && args.len() == 2 {
            if let Ok(len) = args[1].display_name().parse::<usize>() {
                return Ok(TypeExpr::Array {
                    elem: Box::new(args.remove(0)),
                    len,
                    span: start.merge(end),
                });
            }
        }
        Ok(TypeExpr::Named {
            name,
            version,
            args,
            span: start.merge(end),
        })
    }

}
