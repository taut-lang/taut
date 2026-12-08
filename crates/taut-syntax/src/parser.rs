use crate::ast::*;
use crate::lexer::{Token, TokenKind, lex_with_file_id};
use crate::span::{ParseError, Span};
use std::collections::BTreeMap;

pub fn parse(src: &str) -> Result<Program, ParseError> {
    let mut prog = parse_with_file_id(src, 0)?;
    crate::virtual_std::resolve_virtual_std_imports(&mut prog).map_err(|message| ParseError {
        message,
        span: Span::default(),
    })?;
    crate::eval_cfg_attrs(&mut prog);
    crate::comptime::expand_comptime_and_macros(&mut prog).map_err(|message| ParseError {
        message,
        span: Span::default(),
    })?;
    Ok(prog)
}

pub fn parse_with_file_id(src: &str, file_id: u32) -> Result<Program, ParseError> {
    let tokens = lex_with_file_id(src, file_id)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        no_struct_lit: false,
        recover: false,
        errors: Vec::new(),
    };
    let mut prog = parser.parse_program()?;
    crate::assign_node_ids(&mut prog);
    Ok(prog)
}

/// Fault-tolerant parser for IDE/LSP workflows: recovers at statement, block, incomplete
/// member access (`expr.`), and top-level item boundaries, returning a partial `Program`
/// alongside all collected `ParseError`s.
pub fn parse_with_recovery(src: &str, file_id: u32) -> (Program, Vec<ParseError>) {
    let tokens = match lex_with_file_id(src, file_id) {
        Ok(toks) => toks,
        Err(e) => {
            return (
                Program {
                    items: Vec::new(),
                    source_files: Vec::new(),
                    file_packages: Vec::new(),
                    file_pkg_roots: Vec::new(),
                    test_file_ids: Vec::new(),
                    file_visibility: Vec::new(),
                    build_config: BTreeMap::new(),
                    comptime_items: Vec::new(),
                    comptime_diagnostics: Vec::new(),
                    comptime_artifacts: BTreeMap::new(),
                 node_provenance: Default::default() },
                vec![e],
            );
        }
    };
    let mut parser = Parser {
        tokens,
        pos: 0,
        no_struct_lit: false,
        recover: true,
        errors: Vec::new(),
    };
    match parser.parse_program() {
        Ok(mut prog) => {
            crate::assign_node_ids(&mut prog);
            (prog, parser.errors)
        }
        Err(e) => {
            parser.errors.push(e);
            (
                Program {
                    items: Vec::new(),
                    source_files: Vec::new(),
                    file_packages: Vec::new(),
                    file_pkg_roots: Vec::new(),
                    test_file_ids: Vec::new(),
                    file_visibility: Vec::new(),
                    build_config: BTreeMap::new(),
                    comptime_items: Vec::new(),
                    comptime_diagnostics: Vec::new(),
                    comptime_artifacts: BTreeMap::new(),
                 node_provenance: Default::default() },
                parser.errors,
            )
        }
    }
}

pub fn parse_expr_str(src: &str, file_id: u32) -> Result<Expr, ParseError> {
    let tokens = lex_with_file_id(src, file_id)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        no_struct_lit: false,
        recover: false,
        errors: Vec::new(),
    };
    parser.skip_newlines();
    parser.parse_expr()
}

pub fn parse_type_str(src: &str, file_id: u32) -> Result<TypeExpr, ParseError> {
    let tokens = lex_with_file_id(src, file_id)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        no_struct_lit: false,
        recover: false,
        errors: Vec::new(),
    };
    parser.skip_newlines();
    parser.parse_type_expr()
}

fn expr_to_dotted_name(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let mut prefix = expr_to_dotted_name(target)?;
            prefix.push('.');
            prefix.push_str(field);
            Some(prefix)
        }
        _ => None,
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    no_struct_lit: bool,
    recover: bool,
    errors: Vec<ParseError>,
}

impl Parser {
    fn sync_to_stmt_end(&mut self) {
        let mut brace_depth = 0usize;
        if self.peek().kind != TokenKind::Eof && self.peek().kind != TokenKind::RBrace {
            if self.peek().kind == TokenKind::LBrace {
                brace_depth += 1;
            }
            self.bump();
        }
        loop {
            match self.peek().kind {
                TokenKind::Eof => break,
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.bump();
                }
                TokenKind::RBrace => {
                    if brace_depth == 0 {
                        break;
                    }
                    brace_depth -= 1;
                    self.bump();
                }
                TokenKind::Newline | TokenKind::Semi if brace_depth == 0 => {
                    self.bump();
                    break;
                }
                _ => {
                    self.bump();
                }
            }
        }
    }

    fn sync_to_top_level_item(&mut self) {
        let mut brace_depth = 0usize;
        if self.peek().kind != TokenKind::Eof {
            if self.peek().kind == TokenKind::LBrace {
                brace_depth += 1;
            }
            self.bump();
        }
        loop {
            match self.peek().kind {
                TokenKind::Eof => break,
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.bump();
                }
                TokenKind::RBrace => {
                    brace_depth = brace_depth.saturating_sub(1);
                    self.bump();
                }
                TokenKind::Pub
                | TokenKind::Fn
                | TokenKind::Pure
                | TokenKind::Async
                | TokenKind::Unsafe
                | TokenKind::Record
                | TokenKind::Enum
                | TokenKind::Union
                | TokenKind::Interface
                | TokenKind::Impl
                | TokenKind::Type
                | TokenKind::Const
                | TokenKind::Import
                | TokenKind::At
                    if brace_depth == 0 =>
                {
                    break;
                }
                _ => {
                    self.bump();
                }
            }
        }
    }
    fn parse_expr_no_struct_lit(&mut self) -> Result<Expr, ParseError> {
        let prev = self.no_struct_lit;
        self.no_struct_lit = true;
        let res = self.parse_expr();
        self.no_struct_lit = prev;
        res
    }
    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_non_nl(&self) -> &Token {
        let mut p = self.pos;
        while p < self.tokens.len() && self.tokens[p].kind == TokenKind::Newline {
            p += 1;
        }
        &self.tokens[p.min(self.tokens.len() - 1)]
    }

    fn peek_ahead_non_nl(&self, skip: usize) -> &Token {
        let mut p = self.pos;
        let mut seen = 0;
        while p < self.tokens.len() {
            if self.tokens[p].kind != TokenKind::Newline {
                if seen == skip {
                    return &self.tokens[p];
                }
                seen += 1;
            }
            p += 1;
        }
        &self.tokens[self.tokens.len() - 1]
    }

    fn skip_newlines(&mut self) {
        while self.peek().kind == TokenKind::Newline {
            self.pos += 1;
        }
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        self.skip_newlines();
        if &self.peek().kind == kind {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: TokenKind) -> Result<Token, ParseError> {
        self.skip_newlines();
        if self.peek().kind == kind {
            Ok(self.bump())
        } else {
            Err(ParseError {
                message: format!("expected {:?}, found {:?}", kind, self.peek().kind),
                span: self.peek().span,
            })
        }
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == kw)
    }

    fn is_kw_non_nl(&self, kw: &str) -> bool {
        matches!(&self.peek_non_nl().kind, TokenKind::Ident(s) if s == kw)
    }

    fn expect_ident(&mut self) -> Result<(String, Span), ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        if let TokenKind::Ident(s) = tok.kind {
            self.bump();
            return Ok((s, tok.span));
        }
        Err(ParseError {
            message: format!("expected identifier, found {:?}", tok.kind),
            span: tok.span,
        })
    }

    fn expect_attr_segment(&mut self) -> Result<(String, Span), ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        let seg = match &tok.kind {
            TokenKind::Ident(s) => s.clone(),
            TokenKind::Type => "type".into(),
            TokenKind::Record => "record".into(),
            TokenKind::Enum => "enum".into(),
            TokenKind::Interface => "interface".into(),
            TokenKind::Impl => "impl".into(),
            TokenKind::For => "for".into(),
            TokenKind::In => "in".into(),
            TokenKind::Dyn => "dyn".into(),
            TokenKind::Fn => "fn".into(),
            TokenKind::Pure => "pure".into(),
            TokenKind::Async => "async".into(),
            TokenKind::Await => "await".into(),
            TokenKind::Inout => "inout".into(),
            TokenKind::Comptime => "comptime".into(),
            TokenKind::Where => "where".into(),
            TokenKind::Let => "let".into(),
            TokenKind::Var => "var".into(),
            TokenKind::If => "if".into(),
            TokenKind::Else => "else".into(),
            TokenKind::While => "while".into(),
            TokenKind::Break => "break".into(),
            TokenKind::Continue => "continue".into(),
            TokenKind::Defer => "defer".into(),
            TokenKind::Unsafe => "unsafe".into(),
            TokenKind::Extern => "extern".into(),
            TokenKind::Union => "union".into(),
            TokenKind::Const => "const".into(),
            TokenKind::Match => "match".into(),
            TokenKind::Return => "return".into(),
            TokenKind::Assert => "assert".into(),
            TokenKind::Mutate => "mutate".into(),
            TokenKind::Import => "import".into(),
            TokenKind::As => "as".into(),
            TokenKind::Pub => "pub".into(),
            _ => {
                return Err(ParseError {
                    message: format!("expected attribute segment, found {:?}", tok.kind),
                    span: tok.span,
                });
            }
        };
        self.bump();
        Ok((seg, tok.span))
    }

    /// Parses either a bare attribute name (`@must_use`) or a dotted domain attribute (`@gpu.kernel`, `@sync.view`).
    fn parse_attr_path(&mut self) -> Result<(String, Span), ParseError> {
        let (mut name, start) = self.expect_attr_segment()?;
        let mut end = start;
        while self.peek().kind == TokenKind::Dot {
            self.bump();
            let (seg, seg_span) = self.expect_attr_segment()?;
            name.push('.');
            name.push_str(&seg);
            end = seg_span;
        }
        Ok((name, start.merge(end)))
    }

    fn parse_program(&mut self) -> Result<Program, ParseError> {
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
        })
    }

    fn parse_attrs(&mut self) -> Result<Vec<Attr>, ParseError> {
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

    fn parse_items(&mut self) -> Result<Vec<Item>, ParseError> {
        let attrs = self.parse_attrs()?;
        self.skip_newlines();
        if self.peek().kind == TokenKind::Import
            || (self.peek().kind == TokenKind::Pub
                && self.peek_ahead_non_nl(1).kind == TokenKind::Import)
        {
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
        let mut items = match self.peek().kind {
            TokenKind::Type => {
                vec![Item::TypeAlias(self.parse_type_alias(attrs, is_pub)?)]
            }
            TokenKind::Record => vec![self.parse_record_or_bitfield(attrs, is_pub)?],
            TokenKind::Enum => vec![Item::Enum(self.parse_enum(attrs, is_pub)?)],
            TokenKind::Union => vec![Item::Union(self.parse_union(attrs, is_pub)?)],
            TokenKind::Const => vec![Item::Const(self.parse_const(attrs, is_pub)?)],
            TokenKind::Extern => self.parse_extern(attrs, is_pub)?,
            TokenKind::Interface => vec![Item::Interface(self.parse_interface(attrs, is_pub)?)],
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
                if (s == "ghost" || s == "linear")
                    && (self.peek_ahead_non_nl(1).kind == TokenKind::Record
                        || (matches!(
                            &self.peek_ahead_non_nl(1).kind,
                            TokenKind::Ident(s2) if (s2 == "ghost" || s2 == "linear") && s2 != s
                        ) && self.peek_ahead_non_nl(2).kind == TokenKind::Record)) =>
            {
                let mut is_ghost_rec = false;
                let mut is_linear_rec = false;
                while let TokenKind::Ident(m) = &self.peek().kind {
                    if m == "ghost" && !is_ghost_rec {
                        is_ghost_rec = true;
                        self.bump();
                    } else if m == "linear" && !is_linear_rec {
                        is_linear_rec = true;
                        self.bump();
                    } else {
                        break;
                    }
                }
                let mut rec = self.parse_record(attrs, is_pub)?;
                rec.is_ghost = is_ghost_rec;
                rec.is_linear = is_linear_rec;
                vec![Item::Record(rec)]
            }
            _ => {
                return Err(ParseError {
                    message: format!("unexpected token at top-level: {:?}", self.peek().kind),
                    span: self.peek().span,
                });
            }
        };
        if is_pub_pkg {
            for it in &mut items {
                it.set_pub_pkg(true);
            }
        }
        Ok(items)
    }

    fn parse_visibility(&mut self) -> Result<(bool, bool), ParseError> {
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

    fn parse_extern(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<Vec<Item>, ParseError> {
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

    fn parse_extern_fn_sig(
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
            TokenKind::Ident(_) | TokenKind::LParen | TokenKind::LBracket | TokenKind::Fn
        ) {
            let r = self.parse_type_expr()?;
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
            params,
            ret_ty,
            is_variadic,
            link_lib,
            span: start.merge(fstart).merge(end),
        })
    }

    fn parse_record_or_bitfield(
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

    fn parse_union(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<UnionDecl, ParseError> {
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

    fn parse_const(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<ConstDecl, ParseError> {
        let start = self.expect(TokenKind::Const)?.span;
        let (name, _) = self.expect_ident()?;
        let ty = self.parse_type_expr()?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        let end = value.span;
        Ok(ConstDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
            name,
            ty,
            value,
            span: start.merge(end),
        })
    }

    #[allow(clippy::type_complexity)]
    fn parse_type_params_with_bounds(
        &mut self,
    ) -> Result<(Vec<String>, BTreeMap<String, Vec<String>>, BTreeMap<String, Expr>), ParseError> {
        let (params, bounds, _, _, where_preds) = self.parse_type_params_full()?;
        Ok((params, bounds, where_preds))
    }

    /// Parses generic/const/variadic/default type parameter lists:
    /// `[T, K Hash + Eq, R Int where R > 0, ...Shape Int, DType = Float32]`
    #[allow(clippy::type_complexity)]
    fn parse_type_params_full(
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

    fn parse_interface(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
    ) -> Result<InterfaceDecl, ParseError> {
        let start = self.expect(TokenKind::Interface)?.span;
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
                Some(self.parse_type_expr()?)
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

    fn parse_impl(&mut self, attrs: Vec<Attr>) -> Result<ImplDecl, ParseError> {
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

    fn parse_type_alias(
        &mut self,
        attrs: Vec<Attr>,
        is_pub: bool,
    ) -> Result<TypeAliasDecl, ParseError> {
        let start = self.expect(TokenKind::Type)?.span;
        let (name, _) = self.expect_ident()?;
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
        Ok(TypeAliasDecl {
            attrs,
            is_pub,
            is_pub_pkg: false,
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

    fn parse_record(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<RecordDecl, ParseError> {
        let start = self.expect(TokenKind::Record)?.span;
        let (name, _) = self.expect_ident()?;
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
                return Ok(RecordDecl {
                    attrs,
                    is_pub,
                    is_pub_pkg: false,
                    is_ghost: false,
                    is_linear: false,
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
            fields.push(self.parse_field_ext(f_attrs, true)?);
            self.eat_sep();
        }
    }

    fn parse_field(&mut self, attrs: Vec<Attr>) -> Result<FieldDecl, ParseError> {
        self.parse_field_ext(attrs, false)
    }

    fn parse_field_ext(
        &mut self,
        attrs: Vec<Attr>,
        allow_ghost: bool,
    ) -> Result<FieldDecl, ParseError> {
        if let Some(ga) = attrs.iter().find(|a| a.name == "ghost") {
            return Err(ParseError {
                message: "`@ghost` has been replaced by the `ghost` keyword (write `ghost field Type`)".into(),
                span: ga.span,
            });
        }
        let mut is_ghost = false;
        let ghost_start = if allow_ghost
            && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ghost")
            && matches!(self.peek_ahead_non_nl(1).kind, TokenKind::Ident(_))
            && matches!(
                self.tokens.get(self.pos + 2).map(|t| &t.kind),
                Some(
                    TokenKind::Ident(_)
                        | TokenKind::LParen
                        | TokenKind::LBracket
                        | TokenKind::Fn
                        | TokenKind::Dyn
                )
            )
        {
            is_ghost = true;
            Some(self.bump().span)
        } else {
            None
        };
        let (name, nstart) = self.expect_ident()?;
        let start = ghost_start.unwrap_or(nstart);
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
            is_ghost,
            name,
            ty,
            bit_width,
            predicate,
            default,
            span: start.merge(end),
        })
    }

    fn eat_sep(&mut self) {
        while matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semi | TokenKind::Comma
        ) {
            self.bump();
        }
    }

    fn parse_enum(&mut self, attrs: Vec<Attr>, is_pub: bool) -> Result<EnumDecl, ParseError> {
        let start = self.expect(TokenKind::Enum)?.span;
        let (name, _) = self.expect_ident()?;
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
            if self.peek().kind == TokenKind::LBrace {
                self.bump();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBrace {
                        self.bump();
                        break;
                    }
                    fields.push(self.parse_field(Vec::new())?);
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
            let predicate = if self.peek_non_nl().kind == TokenKind::Where {
                self.eat(&TokenKind::Where);
                Some(self.parse_expr()?)
            } else {
                None
            };
            let vend = predicate.as_ref().map(|e| e.span).unwrap_or(vstart);
            variants.push(VariantDecl {
                name: vname,
                fields,
                predicate,
                span: vstart.merge(vend),
            });
            self.eat_sep();
        }
    }

    fn parse_fn(&mut self, mut attrs: Vec<Attr>, is_pub: bool) -> Result<FnDecl, ParseError> {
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
        let (name, _) = self.expect_ident()?;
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
            Some(self.parse_type_expr()?)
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

    fn parse_params(&mut self) -> Result<Vec<ParamDecl>, ParseError> {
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

    fn parse_type_expr(&mut self) -> Result<TypeExpr, ParseError> {
        self.skip_newlines();
        if self.peek().kind == TokenKind::Fn {
            let start = self.bump().span;
            self.expect(TokenKind::LParen)?;
            let mut params = Vec::new();
            let mut end;
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    end = self.bump().span;
                    break;
                }
                params.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    end = self.expect(TokenKind::RParen)?.span;
                    break;
                }
            }
            let ret = if matches!(
                self.peek().kind,
                TokenKind::Ident(_)
                    | TokenKind::Dyn
                    | TokenKind::LParen
                    | TokenKind::LBracket
                    | TokenKind::Fn
            ) {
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
            return Ok(TypeExpr::Fn {
                params,
                ret,
                effects,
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
            let mut elems = Vec::new();
            loop {
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    let end = self.bump().span;
                    return Ok(TypeExpr::Tuple(elems, start.merge(end)));
                }
                elems.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    let end = self.expect(TokenKind::RParen)?.span;
                    return Ok(TypeExpr::Tuple(elems, start.merge(end)));
                }
            }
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

    fn parse_block(&mut self) -> Result<Block, ParseError> {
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
            if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "ghost")
                && matches!(
                    self.peek_ahead_non_nl(1).kind,
                    TokenKind::LBrace | TokenKind::Let | TokenKind::Assert
                )
            {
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
                stmts.push(Stmt::Ghost {
                    body,
                    proof_steps: None,
                    span,
                });
                self.eat_sep();
                continue;
            }
            if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "proof" || s == "by")
                && self.peek_ahead_non_nl(1).kind == TokenKind::LBrace
            {
                let start = self.bump().span;
                self.skip_newlines();
                let (steps, end_span) = self.parse_proof_tactic_block()?;
                let span = start.merge(end_span);
                stmts.push(Stmt::Ghost {
                    body: Block {
                        stmts: Vec::new(),
                        tail: None,
                        span,
                    },
                    proof_steps: Some(steps),
                    span,
                });
                self.eat_sep();
                continue;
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
                        | TokenKind::Mutate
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
                stmts.push(Stmt::Assign {
                    target: expr,
                    op,
                    value,
                    span,
                 id: Default::default() });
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
    fn try_parse_let_record_destructure(&mut self, out: &mut Vec<Stmt>) -> Result<bool, ParseError> {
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
        loop {
            self.skip_newlines();
            if self.peek().kind == TokenKind::RBrace {
                self.bump();
                break;
            }
            if self.peek().kind == TokenKind::DotDot {
                self.bump();
                self.skip_newlines();
                let _ = self.eat(&TokenKind::Comma);
                self.skip_newlines();
                self.expect(TokenKind::RBrace)?;
                break;
            }
            let (fname, fspan) = self.expect_ident()?;
            let (bname, bspan) = if self.eat(&TokenKind::Eq) {
                self.expect_ident()?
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
        let full_span = start.merge(value.span);
        let rec_tmp = format!("__rec_destr_{}", start.start);
        let rec_ty = TypeExpr::Named {
            name: type_name,
            args: type_args,
            version: None,
            span: start.merge(type_end),
        };
        out.push(Stmt::Let {
            name: rec_tmp.clone(),
            ty: Some(rec_ty),
            value,
            is_mut: false,
            span: full_span,
        });
        for (fname, bname, bspan) in bindings {
            if bname == "_" {
                continue;
            }
            out.push(Stmt::Let {
                name: bname,
                ty: None,
                value: Expr {
                    kind: ExprKind::Field {
                        target: Box::new(Expr {
                            kind: ExprKind::Ident(rec_tmp.clone()),
                            span: bspan,
                         id: Default::default() }),
                        field: fname,
                    },
                    span: bspan,
                 id: Default::default() },
                is_mut,
                span: bspan,
            });
        }
        Ok(true)
    }

    fn is_discard_stmt_start(&self) -> bool {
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

    fn is_phase_stmt_start(&self) -> bool {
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

    fn parse_stmt(&mut self) -> Result<Stmt, ParseError> {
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
                    | TokenKind::Minus => true,
                    TokenKind::Ident(s) => {
                        let is_upper = s.chars().next().is_some_and(|c| c.is_ascii_uppercase());
                        let next_kind = &self.peek_ahead_non_nl(1).kind;
                        *next_kind == TokenKind::Dot || (is_upper && *next_kind == TokenKind::LParen)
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
                        if self.peek().kind != TokenKind::Else {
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
                if ty.is_none() && self.peek().kind == TokenKind::Else {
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
            TokenKind::Mutate => {
                let start = self.bump().span;
                let (target, _) = self.expect_ident()?;
                let body = self.parse_block()?;
                let span = start.merge(body.span);
                Ok(Stmt::Mutate { target, body, span })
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

    fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_range()?;
        if self.peek().kind == TokenKind::FatArrow {
            self.bump();
            let right = self.parse_implies()?;
            let span = left.span.merge(right.span);
            return Ok(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Implies,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() });
        }
        Ok(left)
    }

    fn parse_range(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_coalesce()?;
        if self.peek().kind == TokenKind::DotDot {
            self.bump();
            let right = self.parse_coalesce()?;
            let span = left.span.merge(right.span);
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Box::new(left),
                    end: Box::new(right),
                },
                span,
             id: Default::default() });
        }
        if self.peek().kind == TokenKind::DotDotEq {
            self.bump();
            let right = self.parse_coalesce()?;
            let rspan = right.span;
            let span = left.span.merge(rspan);
            let excl_end = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(right),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(1),
                        span: rspan,
                     id: Default::default() }),
                },
                span: rspan,
             id: Default::default() };
            return Ok(Expr {
                kind: ExprKind::Range {
                    start: Box::new(left),
                    end: Box::new(excl_end),
                },
                span,
             id: Default::default() });
        }
        Ok(left)
    }

    fn parse_coalesce(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_or()?;
        if self.peek().kind == TokenKind::QuestionQuestion {
            self.bump();
            self.skip_newlines();
            let right = self.parse_coalesce()?;
            let span = left.span.merge(right.span);
            let bind_name = format!("__coal_{}", span.start);
            return Ok(Expr {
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
                             id: Default::default() },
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
             id: Default::default() });
        }
        Ok(left)
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_and()?;
        while self.peek().kind == TokenKind::PipePipe {
            self.bump();
            self.skip_newlines();
            let right = self.parse_and()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitor()?;
        while self.peek().kind == TokenKind::AmpAmp {
            self.bump();
            self.skip_newlines();
            let right = self.parse_bitor()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_bitor(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitxor()?;
        while self.peek().kind == TokenKind::Pipe {
            self.bump();
            self.skip_newlines();
            let right = self.parse_bitxor()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitand()?;
        while self.peek().kind == TokenKind::Caret {
            self.bump();
            self.skip_newlines();
            let right = self.parse_bitand()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_bitand(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_cmp()?;
        while self.peek().kind == TokenKind::Amp {
            self.bump();
            self.skip_newlines();
            let right = self.parse_cmp()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_cmp(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_shift()?;
        while let Some(op) = match self.peek().kind {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::Le => Some(BinOp::Le),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::Ge => Some(BinOp::Ge),
            _ => None,
        } {
            self.bump();
            self.skip_newlines();
            let right = self.parse_shift()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_add()?;
        while let Some(op) = match self.peek().kind {
            TokenKind::Shl => Some(BinOp::Shl),
            TokenKind::Shr => Some(BinOp::Shr),
            _ => None,
        } {
            self.bump();
            self.skip_newlines();
            let right = self.parse_add()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn fold_concat_balanced(mut terms: Vec<Expr>) -> Expr {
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
                 id: Default::default() };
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
         id: Default::default() }
    }

    fn parse_add(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_mul()?;
        loop {
            let op_opt = match self.peek().kind {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                TokenKind::PlusPlus => Some(BinOp::Concat),
                TokenKind::Newline if self.peek_ahead_non_nl(0).kind == TokenKind::PlusPlus => {
                    self.skip_newlines();
                    Some(BinOp::Concat)
                }
                _ => None,
            };
            let Some(op) = op_opt else {
                break;
            };
            if op == BinOp::Concat {
                let mut terms = vec![left];
                loop {
                    self.bump();
                    self.skip_newlines();
                    terms.push(self.parse_mul()?);
                    match self.peek().kind {
                        TokenKind::PlusPlus => continue,
                        TokenKind::Newline
                            if self.peek_ahead_non_nl(0).kind == TokenKind::PlusPlus =>
                        {
                            self.skip_newlines();
                            continue;
                        }
                        _ => break,
                    }
                }
                left = Self::fold_concat_balanced(terms);
                continue;
            }
            self.bump();
            self.skip_newlines();
            let right = self.parse_mul()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_cast()?;
        while let Some(op) = match self.peek().kind {
            TokenKind::Star => Some(BinOp::Mul),
            TokenKind::Slash => Some(BinOp::Div),
            TokenKind::Percent => Some(BinOp::Mod),
            TokenKind::At => Some(BinOp::MatMul),
            _ => None,
        } {
            self.bump();
            self.skip_newlines();
            let right = self.parse_cast()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_cast(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_unary()?;
        while self.peek().kind == TokenKind::As {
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
            left = Expr {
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
             id: Default::default() };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        self.skip_newlines();
        match self.peek().kind {
            TokenKind::Minus => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let span = start.merge(expr.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Neg,
                        expr: Box::new(expr),
                    },
                    span,
                 id: Default::default() })
            }
            TokenKind::Bang => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let span = start.merge(expr.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(expr),
                    },
                    span,
                 id: Default::default() })
            }
            TokenKind::Tilde => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let span = start.merge(expr.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::BitNot,
                        expr: Box::new(expr),
                    },
                    span,
                 id: Default::default() })
            }
            TokenKind::Await => {
                let start = self.bump().span;
                let inner = self.parse_unary()?;
                let span = start.merge(inner.span);
                Ok(Expr {
                    kind: ExprKind::Await(Box::new(inner)),
                    span,
                 id: Default::default() })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek().kind {
                TokenKind::Question => {
                    let qspan = self.bump().span;
                    let span = expr.span.merge(qspan);
                    expr = Expr {
                        kind: ExprKind::Try(Box::new(expr)),
                        span,
                     id: Default::default() };
                }
                TokenKind::Bang if self.peek_ahead_non_nl(1).kind == TokenKind::LParen => {
                    if let Some(mname) = expr_to_dotted_name(&expr) {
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
                        expr = Expr {
                            kind: ExprKind::MacroCall { name: mname, args },
                            span,
                         id: Default::default() };
                        continue;
                    }
                    break;
                }
                TokenKind::Dot => {
                    let dot_span = self.bump().span;
                    if self.peek().kind == TokenKind::Await {
                        let aspan = self.bump().span;
                        let span = expr.span.merge(aspan);
                        expr = Expr {
                            kind: ExprKind::Await(Box::new(expr)),
                            span,
                         id: Default::default() };
                        continue;
                    }
                    if let TokenKind::Int(idx) = self.peek().kind {
                        let ispan = self.bump().span;
                        let span = expr.span.merge(ispan);
                        expr = Expr {
                            kind: ExprKind::TupleIndex {
                                target: Box::new(expr),
                                index: idx.max(0) as usize,
                            },
                            span,
                         id: Default::default() };
                        continue;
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
                        expr = Expr {
                            kind: ExprKind::Field {
                                target: Box::new(expr),
                                field: String::new(),
                            },
                            span,
                         id: Default::default() };
                        break;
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
                                     id: Default::default() }
                                } else {
                                    self.expect(TokenKind::Eq)?;
                                    unreachable!()
                                };
                                fields.push((fname, fval));
                                self.eat_sep();
                            };
                            expr = Expr {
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
                             id: Default::default() };
                            continue;
                        }
                    }
                    expr = Expr {
                        kind: ExprKind::Field {
                            target: Box::new(expr),
                            field,
                        },
                        span,
                     id: Default::default() };
                }
                TokenKind::LParen => {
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
                    expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(expr),
                            args,
                        },
                        span,
                     id: Default::default() };
                }
                TokenKind::LBracket => {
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
                        expr = Expr {
                            kind: ExprKind::GenericInst {
                                expr: Box::new(expr),
                                type_args: parsed_type_args,
                            },
                            span,
                         id: Default::default() };
                    } else {
                        self.pos = saved;
                        expr = self.parse_bracket_index_or_slice(expr)?;
                    }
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
    fn parse_bracket_index_or_slice(&mut self, expr: Expr) -> Result<Expr, ParseError> {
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

    fn is_pure_place_expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Field { target, .. } => Self::is_pure_place_expr(target),
            _ => false,
        }
    }

    fn parse_numeric_suffix(&mut self, lit_end: usize, is_float: bool) -> Option<(&'static str, Span)> {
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
    fn parse_quantifier_expr(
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

    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(n) => {
                self.bump();
                if let Some((ty_name, sspan)) = self.parse_numeric_suffix(tok.span.end, false) {
                    let is_float_ty = matches!(ty_name, "Float16" | "BFloat16" | "Float32" | "Float64");
                    let lit = Expr {
                        kind: if is_float_ty { ExprKind::Float(n as f64) } else { ExprKind::Int(n) },
                        span: tok.span,
                     id: Default::default() };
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
                        span: tok.span.merge(sspan),
                     id: Default::default() });
                }
                // Support unit suffix like `64 KiB`, `33 ms`, `100 items`, `50 turns`
                if let TokenKind::Ident(u) = &self.peek().kind {
                    if matches!(
                        u.as_str(),
                        "B" | "KiB" | "MiB" | "GiB" | "ms" | "s" | "m" | "items" | "turns" | "batches" | "frames"
                    ) {
                        let unit = u.clone();
                        let uspan = self.bump().span;
                        return Ok(Expr {
                            kind: ExprKind::UnitValue { value: n, unit },
                            span: tok.span.merge(uspan),
                         id: Default::default() });
                    }
                }
                Ok(Expr {
                    kind: ExprKind::Int(n),
                    span: tok.span,
                 id: Default::default() })
            }
            TokenKind::Float(bits) => {
                self.bump();
                let val = f64::from_bits(bits);
                if let Some((ty_name, sspan)) = self.parse_numeric_suffix(tok.span.end, true) {
                    let lit = Expr {
                        kind: ExprKind::Float(val),
                        span: tok.span,
                     id: Default::default() };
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
                        span: tok.span.merge(sspan),
                     id: Default::default() });
                }
                Ok(Expr {
                    kind: ExprKind::Float(val),
                    span: tok.span,
                 id: Default::default() })
            }
            TokenKind::True => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Bool(true),
                    span: tok.span,
                 id: Default::default() })
            }
            TokenKind::False => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Bool(false),
                    span: tok.span,
                 id: Default::default() })
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Str(s),
                    span: tok.span,
                 id: Default::default() })
            }
            TokenKind::FStr(tpl) => {
                self.bump();
                self.desugar_fstring(&tpl, tok.span)
            }
            TokenKind::PipePipe => {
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
                 id: Default::default() })
            }
            TokenKind::Pipe => {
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
                 id: Default::default() })
            }
            TokenKind::If => {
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
                            Some(Box::new(self.parse_primary()?))
                        } else {
                            let blk = self.parse_block()?;
                            let bspan = blk.span;
                            Some(Box::new(Expr {
                                kind: ExprKind::Block(blk),
                                span: bspan,
                             id: Default::default() }))
                        }
                    } else {
                        self.pos = saved_pos;
                        None
                    };
                    let end = else_branch
                        .as_ref()
                        .map(|e| e.span)
                        .unwrap_or(then_span);
                    let span = tok.span.merge(end);
                    let else_expr = match else_branch {
                        Some(eb) => *eb,
                        None => Expr {
                            kind: ExprKind::Block(Block {
                                stmts: Vec::new(),
                                tail: None,
                                span: then_span,
                            }),
                            span: then_span,
                         id: Default::default() },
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
                                     id: Default::default() },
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
                     id: Default::default() });
                }
                let cond = self.parse_expr_no_struct_lit()?;
                let then_block = self.parse_block()?;
                let saved_pos = self.pos;
                let else_branch = if self.eat(&TokenKind::Else) {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::If {
                        Some(Box::new(self.parse_primary()?))
                    } else {
                        let blk = self.parse_block()?;
                        let bspan = blk.span;
                        Some(Box::new(Expr {
                            kind: ExprKind::Block(blk),
                            span: bspan,
                         id: Default::default() }))
                    }
                } else {
                    self.pos = saved_pos;
                    None
                };
                let end = else_branch
                    .as_ref()
                    .map(|e| e.span)
                    .unwrap_or(then_block.span);
                Ok(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(cond),
                        then_block,
                        else_branch,
                    },
                    span: tok.span.merge(end),
                 id: Default::default() })
            }
            TokenKind::Match => {
                self.bump();
                let scrutinee = self.parse_expr_no_struct_lit()?;
                self.expect(TokenKind::LBrace)?;
                let mut arms = Vec::new();
                loop {
                    self.skip_newlines();
                    if self.peek().kind == TokenKind::RBrace {
                        let end = self.bump().span;
                        return Ok(Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(scrutinee),
                                arms,
                            },
                            span: tok.span.merge(end),
                         id: Default::default() });
                    }
                    let arm_start = self.peek().span;
                    let mut patterns = vec![self.parse_pattern()?];
                    while self.eat(&TokenKind::Pipe) {
                        patterns.push(self.parse_pattern()?);
                    }
                    let guard = if self.eat(&TokenKind::If) {
                        Some(self.parse_coalesce()?)
                    } else {
                        None
                    };
                    self.expect(TokenKind::FatArrow)?;
                    let body = self.parse_expr()?;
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
            TokenKind::LParen => {
                self.bump();
                self.skip_newlines();
                if self.peek().kind == TokenKind::RParen {
                    let end = self.bump().span;
                    return Ok(Expr {
                        kind: ExprKind::Tuple(Vec::new()),
                        span: tok.span.merge(end),
                     id: Default::default() });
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
                                span: tok.span.merge(end),
                             id: Default::default() });
                        }
                        elems.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            let end = self.expect(TokenKind::RParen)?.span;
                            return Ok(Expr {
                                kind: ExprKind::Tuple(elems),
                                span: tok.span.merge(end),
                             id: Default::default() });
                        }
                    }
                } else {
                    self.expect(TokenKind::RParen)?;
                    Ok(first)
                }
            }
            TokenKind::LBracket => {
                self.bump();
                self.skip_newlines();
                if self.peek().kind == TokenKind::RBracket {
                    let end = self.bump().span;
                    return Ok(Expr {
                        kind: ExprKind::List(Vec::new()),
                        span: tok.span.merge(end),
                     id: Default::default() });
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
                        span: tok.span.merge(end),
                     id: Default::default() });
                }
                let mut elems = vec![first];
                if self.eat(&TokenKind::Comma) {
                    loop {
                        self.skip_newlines();
                        if self.peek().kind == TokenKind::RBracket {
                            let end = self.bump().span;
                            return Ok(Expr {
                                kind: ExprKind::List(elems),
                                span: tok.span.merge(end),
                             id: Default::default() });
                        }
                        elems.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            let end = self.expect(TokenKind::RBracket)?.span;
                            return Ok(Expr {
                                kind: ExprKind::List(elems),
                                span: tok.span.merge(end),
                             id: Default::default() });
                        }
                    }
                } else {
                    let end = self.expect(TokenKind::RBracket)?.span;
                    return Ok(Expr {
                        kind: ExprKind::List(elems),
                        span: tok.span.merge(end),
                     id: Default::default() });
                }
            }
            TokenKind::Comptime => {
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
                            Some(Box::new(self.parse_primary()?))
                        } else {
                            let blk = self.parse_block()?;
                            let bspan = blk.span;
                            Some(Box::new(Expr {
                                kind: ExprKind::Block(blk),
                                span: bspan,
                             id: Default::default() }))
                        }
                    } else {
                        self.pos = saved_pos;
                        None
                    };
                    let end = else_branch
                        .as_ref()
                        .map(|e| e.span)
                        .unwrap_or(then_block.span);
                    Ok(Expr {
                        kind: ExprKind::ComptimeIf {
                            cond: Box::new(cond),
                            then_block,
                            else_branch,
                        },
                        span: start.merge(end),
                     id: Default::default() })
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
                     id: Default::default() })
                } else {
                    let blk = self.parse_block()?;
                    let span = start.merge(blk.span);
                    Ok(Expr {
                        kind: ExprKind::Comptime(blk),
                        span,
                     id: Default::default() })
                }
            }
            TokenKind::Unsafe => {
                let start = self.bump().span;
                let blk = self.parse_block()?;
                let span = start.merge(blk.span);
                Ok(Expr {
                    kind: ExprKind::Unsafe(blk),
                    span,
                 id: Default::default() })
            }
            TokenKind::LBrace => {
                let blk = self.parse_block()?;
                let span = blk.span;
                Ok(Expr {
                    kind: ExprKind::Block(blk),
                    span,
                 id: Default::default() })
            }
            TokenKind::Label(_) => self.parse_labeled_expr(),
            TokenKind::Break => self.parse_break_expr(tok.span),
            TokenKind::Continue => self.parse_continue_expr(tok.span),
            TokenKind::Ident(s) => {
                // Contextual `loop [invariant ...] { ... }` expression
                if s == "loop"
                    && (self.peek_ahead_non_nl(1).kind == TokenKind::LBrace
                        || matches!(&self.peek_ahead_non_nl(1).kind, TokenKind::Ident(k) if k == "invariant"))
                {
                    return self.parse_loop_expr(None, tok.span);
                }
                // Contextual postcondition `old(expr)` (ordinary variable `old` remains a plain Ident!).
                if s == "old" && self.peek_ahead_non_nl(1).kind == TokenKind::LParen {
                    self.bump();
                    self.bump();
                    let inner = self.parse_expr()?;
                    let end = self.expect(TokenKind::RParen)?.span;
                    return Ok(Expr {
                        kind: ExprKind::Old(Box::new(inner)),
                        span: tok.span.merge(end),
                     id: Default::default() });
                }
                // Hygienic quote fragments: `quote expr { ... }` and `quote items { ... }` (ADR-0004).
                if s == "quote"
                    && matches!(
                        &self.peek_ahead_non_nl(1).kind,
                        TokenKind::Ident(k) if k == "expr" || k == "items"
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
                         id: Default::default() });
                    } else {
                        self.expect(TokenKind::LBrace)?;
                        let mut qitems = Vec::new();
                        loop {
                            self.skip_newlines();
                            if self.peek().kind == TokenKind::RBrace {
                                let end = self.bump().span;
                                return Ok(Expr {
                                    kind: ExprKind::QuoteItems(qitems),
                                    span: start.merge(end),
                                 id: Default::default() });
                            }
                            qitems.extend(self.parse_items()?);
                        }
                    }
                }
                // First-class verification quantifiers:
                // 1. Bounded:   `forall i in lo..hi [@verify.trigger(t)]: pred`
                // 2. Unbounded: `forall x Type [@verify.trigger(t)] { pred }` or `forall x Type: pred`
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
                    return self.parse_quantifier_expr(s == "forall", is_bounded_quant, tok.span);
                }
                self.bump();
                // Check for versioned record literal `Order@v1 { ... }` or `Date { year = 2024, ... }`
                // Only treat `@ident` as a record version when followed immediately by `{` so
                // matrix multiplication `x @ w` and `X @ W` parse cleanly as `BinOp::MatMul`.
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
                                span: tok.span.merge(end),
                             id: Default::default() });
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
                             id: Default::default() }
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
                    span: tok.span,
                 id: Default::default() })
            }
            _ => Err(ParseError {
                message: format!("expected expression, found {:?}", tok.kind),
                span: tok.span,
            }),
        }
    }

    fn parse_int_pat_bound(&mut self) -> Result<(i64, Span), ParseError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(n) => {
                self.bump();
                Ok((n, tok.span))
            }
            TokenKind::Minus => {
                self.bump();
                if let TokenKind::Int(n) = self.peek().kind {
                    let nspan = self.bump().span;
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

    fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        self.skip_newlines();
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(_) | TokenKind::Minus => {
                let (lo, lo_span) = self.parse_int_pat_bound()?;
                if matches!(self.peek().kind, TokenKind::DotDotEq | TokenKind::DotDot) {
                    let inclusive = self.peek().kind == TokenKind::DotDotEq;
                    self.bump();
                    let (hi, hi_span) = self.parse_int_pat_bound()?;
                    Ok(Pattern::Range {
                        start: lo,
                        end: hi,
                        inclusive,
                        span: lo_span.merge(hi_span),
                    })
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
                self.bump();
                if s == "_" {
                    return Ok(Pattern::Wildcard(tok.span));
                }
                let mut full_name = s;
                let mut end = tok.span;
                while self.peek().kind == TokenKind::Dot {
                    self.bump();
                    let (part, pspan) = self.expect_ident()?;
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
                    Ok(Pattern::Variant {
                        name: full_name,
                        binding: None,
                        span: tok.span.merge(end),
                    })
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

    fn parse_let_else(&mut self, start: Span, is_mut: bool) -> Result<Stmt, ParseError> {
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

    fn collect_pat_bindings_ordered(pat: &Pattern, out: &mut Vec<String>) {
        match pat {
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Range { .. } => {}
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

    fn parse_break_stmt(&mut self) -> Result<Stmt, ParseError> {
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

    fn parse_continue_stmt(&mut self) -> Result<Stmt, ParseError> {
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
    fn parse_labeled_stmt(&mut self) -> Result<Stmt, ParseError> {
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
            TokenKind::Ident(s) if s == "loop" => {
                let e = self.parse_loop_expr(Some(lbl), start)?;
                let sp = e.span;
                Ok(Stmt::Expr {
                    expr: e,
                    is_discard: false,
                    span: sp,
                })
            }
            other => Err(ParseError {
                message: format!(
                    "expected `while`, `for`, or `loop` after label `'{}`, found {:?}",
                    lbl, other
                ),
                span: self.peek().span,
            }),
        }
    }

    #[inline(never)]
    fn parse_labeled_expr(&mut self) -> Result<Expr, ParseError> {
        let lbl = match &self.peek().kind {
            TokenKind::Label(l) => l.clone(),
            _ => unreachable!(),
        };
        let start = self.bump().span;
        self.expect(TokenKind::Colon)?;
        self.skip_newlines();
        if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "loop") {
            self.parse_loop_expr(Some(lbl), start)
        } else {
            Err(ParseError {
                message: format!(
                    "expected `loop` after label `'{} ` in expression position",
                    lbl
                ),
                span: self.peek().span,
            })
        }
    }

    #[inline(never)]
    fn parse_break_expr(&mut self, fallback: Span) -> Result<Expr, ParseError> {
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
    fn parse_continue_expr(&mut self, fallback: Span) -> Result<Expr, ParseError> {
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
    fn parse_loop_expr(&mut self, label: Option<String>, start: Span) -> Result<Expr, ParseError> {
        // Consume contextual `loop` identifier
        self.bump();
        let mut invariants = Vec::new();
        loop {
            self.skip_newlines();
            if self.is_kw("invariant") {
                self.bump();
                invariants.push(self.parse_expr_no_struct_lit()?);
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::Loop {
                label,
                invariants,
                body: Box::new(body),
            },
            span,
         id: Default::default() })
    }

    #[inline(never)]
    fn parse_while_stmt(&mut self, label: Option<String>) -> Result<Stmt, ParseError> {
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
    fn parse_for_stmt(&mut self, label: Option<String>) -> Result<Stmt, ParseError> {
        let start = self.bump().span;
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
            ForBinding::Ident(n)
        };
        self.expect(TokenKind::In)?;
        let iter = self.parse_expr()?;
        let step = if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "step") {
            self.bump();
            Some(Box::new(self.parse_expr()?))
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
        // Zero-cost `for (i, x) in xs.enumerate() [invariants] [decreases] { body }` desugaring:
        if step.is_none() {
            if let ForBinding::Tuple(ref names) = binding {
                if names.len() == 2 {
                    if let ExprKind::Call { callee, args } = &iter.kind {
                        if args.is_empty() {
                            if let ExprKind::Field { target, field } = &callee.kind {
                                if field == "enumerate" {
                                    let idx_name = if names[0] == "_" {
                                        format!("__enum_i_{}", start.start)
                                    } else {
                                        names[0].clone()
                                    };
                                    let val_name = names[1].clone();
                                    let tspan = target.span;
                                    let is_pure = Self::is_pure_place_expr(target);
                                    let src_expr = if is_pure {
                                        (**target).clone()
                                    } else {
                                        Expr {
                                            kind: ExprKind::Ident(format!("__enum_src_{}", start.start)),
                                            span: tspan,
                                         id: Default::default() }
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
                                                     id: Default::default() }),
                                                },
                                                span: tspan,
                                             id: Default::default() },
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
                                             id: Default::default() }),
                                            end: Box::new(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("len".into()),
                                                        span: tspan,
                                                     id: Default::default() }),
                                                    args: vec![CallArg {
                                                        name: None,
                                                        value: src_expr.clone(),
                                                    }],
                                                },
                                                span: tspan,
                                             id: Default::default() }),
                                        },
                                        span: tspan,
                                     id: Default::default() };
                                    let for_stmt = Stmt::For {
                                        label: label.clone(),
                                        binding: ForBinding::Ident(idx_name),
                                        iter: range_iter,
                                        step: None,
                                        invariants,
                                        decreases,
                                        body,
                                        span,
                                    };
                                    if is_pure {
                                        return Ok(for_stmt);
                                    } else {
                                        return Ok(Stmt::Expr {
                                            expr: Expr {
                                                kind: ExprKind::Block(Block {
                                                    stmts: vec![
                                                        Stmt::Let {
                                                            name: format!("__enum_src_{}", start.start),
                                                            ty: None,
                                                            value: (**target).clone(),
                                                            is_mut: false,
                                                            span: tspan,
                                                        },
                                                        for_stmt,
                                                    ],
                                                    tail: None,
                                                    span,
                                                }),
                                                span,
                                             id: Default::default() },
                                            is_discard: false,
                                            span,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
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
    fn parse_record_pattern(&mut self, full_name: String, start: Span) -> Result<Pattern, ParseError> {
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
            let subpat = if self.eat(&TokenKind::Eq) {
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

    fn block_diverges(blk: &Block) -> bool {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => return true,
                Stmt::Expr { expr, .. } if Self::expr_diverges(expr) => return true,
                _ => {}
            }
        }
        blk.tail.as_ref().is_some_and(|e| Self::expr_diverges(e))
    }

    fn expr_diverges(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call { callee, .. } => {
                matches!(&callee.kind, ExprKind::Ident(f) if f == "panic" || f == "unreachable")
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => Self::block_diverges(b),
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

    fn skip_byte_lit_bytes(b: &[u8], idx: usize) -> Option<usize> {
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

    fn split_fstring_spec(inner: &str) -> (&str, Option<&str>) {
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

    fn desugar_fstring_spec(inner_expr: Expr, raw_spec: &str, span: Span) -> Result<Expr, ParseError> {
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

    fn desugar_fstring(&self, tpl: &str, span: Span) -> Result<Expr, ParseError> {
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
                    tokens: inner_toks,
                    pos: 0,
                    no_struct_lit: false,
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

    /// Parses a Layer-3 `proof { ... }` LCF tactic block, capturing each tactic step (`tactic args...`)
    /// with its exact source `Span` for the kernel elaborator and LSP Live Goal Panel.
    fn parse_proof_tactic_block(&mut self) -> Result<(Vec<ProofTacticStep>, Span), ParseError> {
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
