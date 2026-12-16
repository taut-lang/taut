mod exprs;
mod exprs_postfix;
mod items;
mod match_and_bits;
mod patterns;
mod stmts;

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
        src,
        tokens,
        pos: 0,
        no_struct_lit: false,
        in_fn_ret_ty: false,
        paren_depth: 0,
        recursion_depth: 0,
        quote_items_depth: 0,
        synth_counter: 0,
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
                    node_provenance: Default::default(),
                    target_cfg: crate::active_target_cfg(),
                    target_filtered_files: Default::default(),
                    embedded_assets: Vec::new(),
                    embedded_dir_consts: Default::default(),
                },
                vec![e],
            );
        }
    };
    let mut parser = Parser {
        src,
        tokens,
        pos: 0,
        no_struct_lit: false,
        in_fn_ret_ty: false,
        paren_depth: 0,
        recursion_depth: 0,
        quote_items_depth: 0,
        synth_counter: 0,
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
                    node_provenance: Default::default(),
                    target_cfg: crate::active_target_cfg(),
                    target_filtered_files: Default::default(),
                    embedded_assets: Vec::new(),
                    embedded_dir_consts: Default::default(),
                },
                parser.errors,
            )
        }
    }
}

pub fn parse_expr_str(src: &str, file_id: u32) -> Result<Expr, ParseError> {
    let tokens = lex_with_file_id(src, file_id)?;
    let mut parser = Parser {
        src,
        tokens,
        pos: 0,
        no_struct_lit: false,
        in_fn_ret_ty: false,
        paren_depth: 0,
        recursion_depth: 0,
        quote_items_depth: 0,
        synth_counter: 0,
        recover: false,
        errors: Vec::new(),
    };
    parser.skip_newlines();
    parser.parse_expr()
}

pub fn parse_type_str(src: &str, file_id: u32) -> Result<TypeExpr, ParseError> {
    let tokens = lex_with_file_id(src, file_id)?;
    let mut parser = Parser {
        src,
        tokens,
        pos: 0,
        no_struct_lit: false,
        in_fn_ret_ty: false,
        paren_depth: 0,
        recursion_depth: 0,
        quote_items_depth: 0,
        synth_counter: 0,
        recover: false,
        errors: Vec::new(),
    };
    parser.skip_newlines();
    parser.parse_type_expr()
}

pub fn parse_match_arms_str(src: &str, file_id: u32) -> Result<Vec<MatchArm>, ParseError> {
    let wrapped = format!("{}\n}}", src);
    let tokens = lex_with_file_id(&wrapped, file_id)?;
    let mut parser = Parser {
        src: &wrapped,
        tokens,
        pos: 0,
        no_struct_lit: false,
        in_fn_ret_ty: false,
        paren_depth: 0,
        recursion_depth: 0,
        quote_items_depth: 0,
        synth_counter: 0,
        recover: false,
        errors: Vec::new(),
    };
    let (arms, _) = parser.parse_match_arm_list()?;
    Ok(arms)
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

const MAX_PARSE_DEPTH: usize = 64;

struct Parser<'a> {
    src: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    no_struct_lit: bool,
    in_fn_ret_ty: bool,
    paren_depth: usize,
    recursion_depth: usize,
    quote_items_depth: usize,
    synth_counter: u32,
    recover: bool,
    errors: Vec<ParseError>,
}

impl<'a> Parser<'a> {
    /// Generates a deterministic, span-independent synthetic local identifier (zero `span.start` keys).
    #[inline]
    pub(super) fn fresh_synth_ident(&mut self, prefix: &str) -> String {
        let id = self.synth_counter;
        self.synth_counter = self.synth_counter.wrapping_add(1);
        format!("{}_{}", prefix, id)
    }
    #[inline]
    pub(super) fn enter_parse_depth(&mut self) -> Result<(), ParseError> {
        if self.recursion_depth >= MAX_PARSE_DEPTH {
            return Err(ParseError {
                message: format!(
                    "syntax nesting depth exceeds maximum limit ({})",
                    MAX_PARSE_DEPTH
                ),
                span: self.peek().span,
            });
        }
        self.recursion_depth += 1;
        Ok(())
    }

    #[inline]
    pub(super) fn leave_parse_depth(&mut self) {
        self.recursion_depth = self.recursion_depth.saturating_sub(1);
    }
    /// Parses a declaration identifier, or — when inside `quote items { ... }` — an explicit
    /// `unquote_ident(<expr>)` splice in declaration name position (e.g.
    /// `pub pure fn unquote_ident(nm)(x Int) Int`). When `require_following_open` is true (`fn`),
    /// only consumes `unquote_ident(...)` if immediately followed by `(` or `[`, preserving
    /// literal `fn unquote_ident(x Int)` declarations.
    pub(super) fn parse_decl_name(
        &mut self,
        require_following_open: bool,
    ) -> Result<(String, Span), ParseError> {
        if self.quote_items_depth > 0
            && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "unquote_ident")
            && matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::LParen)
            )
        {
            let saved_pos = self.pos;
            let start_span = self.bump().span;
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
            if let Ok((expr, end)) = end_res {
                let ok_follow = !require_following_open
                    || matches!(self.peek().kind, TokenKind::LParen | TokenKind::LBracket);
                if ok_follow {
                    let raw = self
                        .src
                        .get(expr.span.start..expr.span.end)
                        .unwrap_or("")
                        .trim();
                    return Ok((
                        format!("{}{}", crate::UNQUOTE_IDENT_NAME_PREFIX, raw),
                        start_span.merge(end),
                    ));
                }
            }
            self.pos = saved_pos;
        }
        self.expect_ident()
    }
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
                | TokenKind::Trait
                | TokenKind::Impl
                | TokenKind::Type
                | TokenKind::Const
                | TokenKind::Import
                | TokenKind::At
                    if brace_depth == 0 =>
                {
                    break;
                }
                TokenKind::Ident(ref s)
                    if brace_depth == 0 && s == "alias" && self.is_contextual_alias_decl() =>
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
            TokenKind::Trait => "trait".into(),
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

}
