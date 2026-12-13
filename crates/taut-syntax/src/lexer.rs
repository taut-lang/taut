use crate::span::{ParseError, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Literals & Identifiers
    Ident(String),
    Int(i64),
    Float(u64),
    Str(String),
    FStr(String),
    /// Zero-alloc static NUL-terminated C string literal `c"..."` (stores bytes including trailing `\0`, D-55).
    CStr(Vec<u8>),
    /// Zero-alloc static `.rodata` byte span literal `b"..."` (stores raw bytes, D-55).
    ByteStr(Vec<u8>),
    /// Loop label such as `'outer` (stores the label name without leading `'`).
    Label(String),

    // Core Keywords (36 pure, general-purpose keywords; domain/contract words are attributes or contextual!)
    Import,
    As,
    Pub,
    Type,
    Record,
    Enum,
    Interface,
    Impl,
    For,
    In,
    Dyn,
    Fn,
    Pure,
    Async,
    Await,
    Inout,
    Comptime,
    Where,
    Let,
    Var,
    If,
    Else,
    While,
    Break,
    Continue,
    Defer,
    Unsafe,
    Extern,
    Union,
    Const,
    Match,
    Return,
    Assert,
    Mutate,
    True,
    False,

    // Punctuation & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    Dot,
    DotDot,
    DotDotEq,
    DotDotDot,
    Tilde,
    Question,
    QuestionQuestion,
    At,
    Eq,
    EqEq,
    BangEq,
    Bang,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    PlusPlus,
    PlusEq,
    Minus,
    MinusEq,
    Star,
    StarEq,
    Slash,
    SlashEq,
    Percent,
    Amp,
    AmpEq,
    AmpAmp,
    Pipe,
    PipeEq,
    PipePipe,
    Caret,
    CaretEq,
    Shl,
    ShlEq,
    Shr,
    ShrEq,
    FatArrow,
    Newline,
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn lex(src: &str) -> Result<Vec<Token>, ParseError> {
    lex_with_file_id(src, 0)
}

pub fn lex_with_file_id(src: &str, file_id: u32) -> Result<Vec<Token>, ParseError> {
    let mk_span = |s: usize, e: usize, l: usize, c: usize| Span::new_in_file(s, e, l, c, file_id);
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut line = 1;
    let mut col = 1;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let ch = bytes[i] as char;
        match ch {
            ' ' | '\t' | '\r' => {
                i += 1;
                col += 1;
            }
            '\n' => {
                let span = mk_span(i, i + 1, line, col);
                tokens.push(Token {
                    kind: TokenKind::Newline,
                    span,
                });
                i += 1;
                line += 1;
                col = 1;
            }
            '/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                    col += 1;
                }
            }
            '/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                let start = i;
                let sline = line;
                let scol = col;
                i += 2;
                col += 2;
                let mut closed = false;
                while i + 1 < bytes.len() {
                    if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                        i += 2;
                        col += 2;
                        closed = true;
                        break;
                    }
                    if bytes[i] == b'\n' {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
                if !closed {
                    return Err(ParseError {
                        message: "unterminated block comment".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
            }
            '"' => {
                let start = i;
                let sline = line;
                let scol = col;
                // Triple-quoted multiline string literal: `""" ... """`
                if i + 2 < bytes.len() && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                    i += 3;
                    col += 3;
                    if i < bytes.len() && bytes[i] == b'\r' {
                        i += 1;
                    }
                    if i < bytes.len() && bytes[i] == b'\n' {
                        i += 1;
                        line += 1;
                        col = 1;
                    }
                    let mut raw: Vec<u8> = Vec::new();
                    let mut closed = false;
                    while i < bytes.len() {
                        if i + 2 < bytes.len()
                            && bytes[i] == b'"'
                            && bytes[i + 1] == b'"'
                            && bytes[i + 2] == b'"'
                        {
                            i += 3;
                            col += 3;
                            closed = true;
                            break;
                        }
                        let b = bytes[i];
                        if b == b'\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        raw.push(b);
                        i += 1;
                    }
                    if !closed {
                        return Err(ParseError {
                            message: "unterminated triple-quoted string literal".into(),
                            span: mk_span(start, i, sline, scol),
                        });
                    }
                    let s = String::from_utf8_lossy(&raw).into_owned();
                    let trimmed = strip_trailing_closing_indent(&s);
                    let dedented = dedent_multiline(trimmed);
                    tokens.push(Token {
                        kind: TokenKind::Str(dedented),
                        span: mk_span(start, i, sline, scol),
                    });
                    continue;
                }
                i += 1;
                col += 1;
                let mut raw: Vec<u8> = Vec::new();
                let mut closed = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if b == b'"' {
                        i += 1;
                        col += 1;
                        closed = true;
                        break;
                    }
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                        col += 1;
                        match bytes[i] {
                            b'n' => raw.push(b'\n'),
                            b't' => raw.push(b'\t'),
                            b'r' => raw.push(b'\r'),
                            b'0' => raw.push(0),
                            b'\\' => raw.push(b'\\'),
                            b'"' => raw.push(b'"'),
                            b'x' if i + 2 < bytes.len() => {
                                let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
                                if let Ok(v) = u8::from_str_radix(hex, 16) {
                                    raw.push(v);
                                    i += 2;
                                    col += 2;
                                } else {
                                    raw.push(b'x');
                                }
                            }
                            other => raw.push(other),
                        }
                        i += 1;
                        col += 1;
                    } else {
                        if b == b'\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        raw.push(b);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(ParseError {
                        message: "unterminated string literal".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
                let s = String::from_utf8_lossy(&raw).into_owned();
                tokens.push(Token {
                    kind: TokenKind::Str(s),
                    span: mk_span(start, i, sline, scol),
                });
            }
            'c' if i + 1 < bytes.len() && bytes[i + 1] == b'"' => {
                let start = i;
                let sline = line;
                let scol = col;
                i += 2;
                col += 2;
                let mut raw: Vec<u8> = Vec::new();
                let mut closed = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if b == b'"' {
                        i += 1;
                        col += 1;
                        closed = true;
                        break;
                    }
                    if b == 0 {
                        return Err(ParseError {
                            message: "c\"...\" literal cannot contain interior NUL byte (use b\"...\" for arbitrary byte slices)".into(),
                            span: mk_span(start, i + 1, sline, scol),
                        });
                    }
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                        col += 1;
                        match bytes[i] {
                            b'n' => raw.push(b'\n'),
                            b't' => raw.push(b'\t'),
                            b'r' => raw.push(b'\r'),
                            b'0' => {
                                return Err(ParseError {
                                    message: "c\"...\" literal cannot contain interior NUL escape `\\0` (use b\"...\" for arbitrary byte slices)".into(),
                                    span: mk_span(start, i + 1, sline, scol),
                                });
                            }
                            b'\\' => raw.push(b'\\'),
                            b'"' => raw.push(b'"'),
                            b'\'' => raw.push(b'\''),
                            b'x' => {
                                if i + 2 >= bytes.len() {
                                    return Err(ParseError {
                                        message: "expected two hex digits after `\\x` in c\"...\" literal".into(),
                                        span: mk_span(start, bytes.len(), sline, scol),
                                    });
                                }
                                let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
                                let v = u8::from_str_radix(hex, 16).map_err(|_| ParseError {
                                    message: format!("invalid hex escape `\\x{}` in c\"...\" literal", hex),
                                    span: mk_span(start, i + 3, sline, scol),
                                })?;
                                if v == 0 {
                                    return Err(ParseError {
                                        message: "c\"...\" literal cannot contain interior NUL escape `\\x00` (use b\"...\" for arbitrary byte slices)".into(),
                                        span: mk_span(start, i + 3, sline, scol),
                                    });
                                }
                                raw.push(v);
                                i += 2;
                                col += 2;
                            }
                            other => raw.push(other),
                        }
                        i += 1;
                        col += 1;
                    } else {
                        if b == b'\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        raw.push(b);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(ParseError {
                        message: "unterminated c\"...\" string literal".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
                raw.push(0); // Guaranteed NUL terminator in `.rodata` (D-55)
                tokens.push(Token {
                    kind: TokenKind::CStr(raw),
                    span: mk_span(start, i, sline, scol),
                });
            }
            'b' if i + 1 < bytes.len() && bytes[i + 1] == b'"' => {
                let start = i;
                let sline = line;
                let scol = col;
                i += 2;
                col += 2;
                let mut raw: Vec<u8> = Vec::new();
                let mut closed = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if b == b'"' {
                        i += 1;
                        col += 1;
                        closed = true;
                        break;
                    }
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                        col += 1;
                        match bytes[i] {
                            b'n' => raw.push(b'\n'),
                            b't' => raw.push(b'\t'),
                            b'r' => raw.push(b'\r'),
                            b'0' => raw.push(0),
                            b'\\' => raw.push(b'\\'),
                            b'"' => raw.push(b'"'),
                            b'\'' => raw.push(b'\''),
                            b'x' => {
                                if i + 2 >= bytes.len() {
                                    return Err(ParseError {
                                        message: "expected two hex digits after `\\x` in b\"...\" literal".into(),
                                        span: mk_span(start, bytes.len(), sline, scol),
                                    });
                                }
                                let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
                                let v = u8::from_str_radix(hex, 16).map_err(|_| ParseError {
                                    message: format!("invalid hex escape `\\x{}` in b\"...\" literal", hex),
                                    span: mk_span(start, i + 3, sline, scol),
                                })?;
                                raw.push(v);
                                i += 2;
                                col += 2;
                            }
                            other => raw.push(other),
                        }
                        i += 1;
                        col += 1;
                    } else {
                        if b == b'\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        raw.push(b);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(ParseError {
                        message: "unterminated b\"...\" byte string literal".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
                tokens.push(Token {
                    kind: TokenKind::ByteStr(raw),
                    span: mk_span(start, i, sline, scol),
                });
            }
            'b' if i + 1 < bytes.len() && bytes[i + 1] == b'\'' => {
                let start = i;
                let sline = line;
                let scol = col;
                i += 2;
                col += 2;
                if i >= bytes.len() {
                    return Err(ParseError {
                        message: "unterminated byte literal".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
                let val: u8 = if bytes[i] == b'\\' {
                    i += 1;
                    col += 1;
                    if i >= bytes.len() {
                        return Err(ParseError {
                            message: "unterminated escape in byte literal".into(),
                            span: mk_span(start, i, sline, scol),
                        });
                    }
                    let esc = bytes[i];
                    i += 1;
                    col += 1;
                    match esc {
                        b'n' => b'\n',
                        b'r' => b'\r',
                        b't' => b'\t',
                        b'0' => 0,
                        b'\\' => b'\\',
                        b'\'' => b'\'',
                        b'"' => b'"',
                        b'x' => {
                            if i + 2 > bytes.len() {
                                return Err(ParseError {
                                    message: "expected two hex digits after `\\x` in byte literal".into(),
                                    span: mk_span(start, i, sline, scol),
                                });
                            }
                            let hex = std::str::from_utf8(&bytes[i..i + 2]).unwrap_or("");
                            let v = u8::from_str_radix(hex, 16).map_err(|_| ParseError {
                                message: format!("invalid hex escape `\\x{}` in byte literal", hex),
                                span: mk_span(start, i + 2, sline, scol),
                            })?;
                            i += 2;
                            col += 2;
                            v
                        }
                        other => {
                            return Err(ParseError {
                                message: format!("unknown escape `\\{}` in byte literal", other as char),
                                span: mk_span(start, i, sline, scol),
                            });
                        }
                    }
                } else if bytes[i] == b'\'' {
                    return Err(ParseError {
                        message: "empty byte literal `b''`".into(),
                        span: mk_span(start, i + 1, sline, scol),
                    });
                } else if bytes[i] >= 0x20 && bytes[i] <= 0x7E {
                    let v = bytes[i];
                    i += 1;
                    col += 1;
                    v
                } else {
                    return Err(ParseError {
                        message: "byte literal must be a single ASCII character or escape (`\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\'`, `\\\"`, `\\xNN`)".into(),
                        span: mk_span(start, i + 1, sline, scol),
                    });
                };
                if i >= bytes.len() || bytes[i] != b'\'' {
                    return Err(ParseError {
                        message: "unterminated byte literal (expected closing `'`)".into(),
                        span: mk_span(start, (i + 1).min(bytes.len()), sline, scol),
                    });
                }
                i += 1;
                col += 1;
                tokens.push(Token {
                    kind: TokenKind::Int(val as i64),
                    span: mk_span(start, i, sline, scol),
                });
            }
            'f' if i + 1 < bytes.len() && bytes[i + 1] == b'"' => {
                let start = i;
                let sline = line;
                let scol = col;
                // Multi-line dedented interpolated string: `f"""..."""`
                if i + 3 < bytes.len() && bytes[i + 2] == b'"' && bytes[i + 3] == b'"' {
                    i += 4;
                    col += 4;
                    if i < bytes.len() && bytes[i] == b'\n' {
                        i += 1;
                        line += 1;
                        col = 1;
                    } else if i + 1 < bytes.len() && bytes[i] == b'\r' && bytes[i + 1] == b'\n' {
                        i += 2;
                        line += 1;
                        col = 1;
                    }
                    let mut raw: Vec<u8> = Vec::new();
                    let mut closed = false;
                    let mut brace_depth = 0usize;
                    let mut in_expr_str = false;
                    while i < bytes.len() {
                        if brace_depth == 0
                            && i + 2 < bytes.len()
                            && bytes[i] == b'"'
                            && bytes[i + 1] == b'"'
                            && bytes[i + 2] == b'"'
                        {
                            i += 3;
                            col += 3;
                            closed = true;
                            break;
                        }
                        let b = bytes[i];
                        if brace_depth > 0 {
                            if in_expr_str {
                                raw.push(b);
                                if b == b'\\' && i + 1 < bytes.len() {
                                    i += 1;
                                    col += 1;
                                    raw.push(bytes[i]);
                                } else if b == b'"' {
                                    in_expr_str = false;
                                }
                                if b == b'\n' { line += 1; col = 1; } else { col += 1; }
                                i += 1;
                                continue;
                            }
                            if b == b'"' {
                                in_expr_str = true;
                            } else if b == b'{' {
                                brace_depth += 1;
                            } else if b == b'}' {
                                brace_depth -= 1;
                            }
                            raw.push(b);
                            if b == b'\n' { line += 1; col = 1; } else { col += 1; }
                            i += 1;
                            continue;
                        }
                        if b == b'{' {
                            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                                raw.push(b'{');
                                raw.push(b'{');
                                i += 2;
                                col += 2;
                                continue;
                            }
                            brace_depth = 1;
                            raw.push(b'{');
                            i += 1;
                            col += 1;
                            continue;
                        }
                        if b == b'\\' && i + 1 < bytes.len() {
                            i += 1;
                            col += 1;
                            match bytes[i] {
                                b'n' => raw.push(b'\n'),
                                b't' => raw.push(b'\t'),
                                b'r' => raw.push(b'\r'),
                                b'0' => raw.push(0),
                                b'\\' => raw.push(b'\\'),
                                b'"' => raw.push(b'"'),
                                other => {
                                    raw.push(b'\\');
                                    raw.push(other);
                                }
                            }
                            i += 1;
                            col += 1;
                        } else {
                            if b == b'\n' { line += 1; col = 1; } else { col += 1; }
                            raw.push(b);
                            i += 1;
                        }
                    }
                    if !closed {
                        return Err(ParseError {
                            message: "unterminated triple-quoted interpolated string literal".into(),
                            span: mk_span(start, i, sline, scol),
                        });
                    }
                    let s = String::from_utf8_lossy(&raw).into_owned();
                    let trimmed = strip_trailing_closing_indent(&s);
                    let dedented = dedent_multiline(trimmed);
                    tokens.push(Token {
                        kind: TokenKind::FStr(dedented),
                        span: mk_span(start, i, sline, scol),
                    });
                    continue;
                }
                i += 2;
                col += 2;
                let mut raw: Vec<u8> = Vec::new();
                let mut closed = false;
                let mut brace_depth = 0usize;
                let mut in_expr_str = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if brace_depth > 0 {
                        if in_expr_str {
                            raw.push(b);
                            if b == b'\\' && i + 1 < bytes.len() {
                                i += 1;
                                col += 1;
                                raw.push(bytes[i]);
                            } else if b == b'"' {
                                in_expr_str = false;
                            }
                            if b == b'\n' { line += 1; col = 1; } else { col += 1; }
                            i += 1;
                            continue;
                        }
                        if b == b'b' && i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                            // Copy byte literal verbatim inside `{ ... }` so `b'"'` / `b'{'` / `b'}'` do not affect brace or string state
                            raw.push(b);
                            raw.push(b'\'');
                            i += 2;
                            col += 2;
                            if i < bytes.len() && bytes[i] == b'\\' {
                                raw.push(bytes[i]);
                                i += 1;
                                col += 1;
                                if i < bytes.len() {
                                    let esc = bytes[i];
                                    raw.push(esc);
                                    i += 1;
                                    col += 1;
                                    if esc == b'x' {
                                        for _ in 0..2 {
                                            if i < bytes.len() {
                                                raw.push(bytes[i]);
                                                i += 1;
                                                col += 1;
                                            }
                                        }
                                    }
                                }
                            } else if i < bytes.len() && bytes[i] != b'\'' {
                                raw.push(bytes[i]);
                                i += 1;
                                col += 1;
                            }
                            if i < bytes.len() && bytes[i] == b'\'' {
                                raw.push(b'\'');
                                i += 1;
                                col += 1;
                            }
                            continue;
                        }
                        if b == b'"' {
                            in_expr_str = true;
                        } else if b == b'{' {
                            brace_depth += 1;
                        } else if b == b'}' {
                            brace_depth -= 1;
                        }
                        raw.push(b);
                        if b == b'\n' { line += 1; col = 1; } else { col += 1; }
                        i += 1;
                        continue;
                    }
                    if b == b'"' {
                        i += 1;
                        col += 1;
                        closed = true;
                        break;
                    }
                    if b == b'{' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                            raw.push(b'{');
                            raw.push(b'{');
                            i += 2;
                            col += 2;
                            continue;
                        }
                        brace_depth = 1;
                        raw.push(b'{');
                        i += 1;
                        col += 1;
                        continue;
                    }
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                        col += 1;
                        match bytes[i] {
                            b'n' => raw.push(b'\n'),
                            b't' => raw.push(b'\t'),
                            b'r' => raw.push(b'\r'),
                            b'0' => raw.push(0),
                            b'\\' => raw.push(b'\\'),
                            b'"' => raw.push(b'"'),
                            other => raw.push(other),
                        }
                        i += 1;
                        col += 1;
                    } else {
                        if b == b'\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        raw.push(b);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(ParseError {
                        message: "unterminated interpolated string literal".into(),
                        span: mk_span(start, i, sline, scol),
                    });
                }
                let s = String::from_utf8_lossy(&raw).into_owned();
                tokens.push(Token {
                    kind: TokenKind::FStr(s),
                    span: mk_span(start, i, sline, scol),
                });
            }
            '0'..='9' => {
                let start = i;
                let scol = col;
                // Support 0x (hex), 0b (binary), 0o (octal) integer literals
                if bytes[i] == b'0' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O') {
                    let radix = match bytes[i + 1] {
                        b'x' | b'X' => 16u32,
                        b'b' | b'B' => 2u32,
                        _ => 8u32,
                    };
                    i += 2;
                    col += 2;
                    let mut digits = String::new();
                    while i < bytes.len() {
                        let c = bytes[i] as char;
                        if c == '_' {
                            i += 1;
                            col += 1;
                        } else if c.is_digit(radix) {
                            digits.push(c);
                            i += 1;
                            col += 1;
                        } else {
                            break;
                        }
                    }
                    let val = u64::from_str_radix(&digits, radix).map_err(|_| ParseError {
                        message: format!("invalid radix-{} integer literal `{}`", radix, digits),
                        span: mk_span(start, i, line, scol),
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::Int(val as i64),
                        span: mk_span(start, i, line, scol),
                    });
                    continue;
                }
                let mut num_str = String::new();
                let mut is_float = false;
                while i < bytes.len() {
                    let c = bytes[i] as char;
                    if c.is_ascii_digit() {
                        num_str.push(c);
                        i += 1;
                        col += 1;
                    } else if c == '_' {
                        i += 1;
                        col += 1;
                    } else {
                        break;
                    }
                }
                if i + 1 < bytes.len() && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                    is_float = true;
                    num_str.push('.');
                    i += 1;
                    col += 1;
                    while i < bytes.len() {
                        let c = bytes[i] as char;
                        if c.is_ascii_digit() {
                            num_str.push(c);
                            i += 1;
                            col += 1;
                        } else if c == '_' {
                            i += 1;
                            col += 1;
                        } else {
                            break;
                        }
                    }
                }
                if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
                    let mut look = i + 1;
                    if look < bytes.len() && (bytes[look] == b'+' || bytes[look] == b'-') {
                        look += 1;
                    }
                    if look < bytes.len() && bytes[look].is_ascii_digit() {
                        is_float = true;
                        num_str.push(bytes[i] as char);
                        i += 1;
                        col += 1;
                        if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                            num_str.push(bytes[i] as char);
                            i += 1;
                            col += 1;
                        }
                        while i < bytes.len() {
                            let c = bytes[i] as char;
                            if c.is_ascii_digit() {
                                num_str.push(c);
                                i += 1;
                                col += 1;
                            } else if c == '_' {
                                i += 1;
                                col += 1;
                            } else {
                                break;
                            }
                        }
                    }
                }
                if is_float {
                    let val: f64 = num_str.parse().map_err(|_| ParseError {
                        message: format!("invalid float literal `{}`", num_str),
                        span: mk_span(start, i, line, scol),
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::Float(val.to_bits()),
                        span: mk_span(start, i, line, scol),
                    });
                } else {
                    let val: i64 = num_str
                        .parse::<i64>()
                        .or_else(|_| num_str.parse::<u64>().map(|u| u as i64))
                        .map_err(|_| ParseError {
                            message: format!("invalid integer literal `{}`", num_str),
                            span: mk_span(start, i, line, scol),
                        })?;
                    tokens.push(Token {
                        kind: TokenKind::Int(val),
                        span: mk_span(start, i, line, scol),
                    });
                }
            }
            'a'..='z' | 'A'..='Z' | '_' => {
                let start = i;
                let scol = col;
                while i < bytes.len() {
                    let c = bytes[i] as char;
                    if c.is_ascii_alphanumeric() || c == '_' {
                        i += 1;
                        col += 1;
                    } else {
                        break;
                    }
                }
                let word = &src[start..i];
                let kind = match word {
                    "import" => TokenKind::Import,
                    "as" => TokenKind::As,
                    "pub" => TokenKind::Pub,
                    "type" => TokenKind::Type,
                    "record" => TokenKind::Record,
                    "enum" => TokenKind::Enum,
                    "interface" => TokenKind::Interface,
                    "impl" => TokenKind::Impl,
                    "for" => TokenKind::For,
                    "in" => TokenKind::In,
                    "dyn" => TokenKind::Dyn,
                    "fn" => TokenKind::Fn,
                    "pure" => TokenKind::Pure,
                    "async" => TokenKind::Async,
                    "await" => TokenKind::Await,
                    "inout" => TokenKind::Inout,
                    "comptime" => TokenKind::Comptime,
                    "where" => TokenKind::Where,
                    "let" => TokenKind::Let,
                    "var" => TokenKind::Var,
                    "if" => TokenKind::If,
                    "else" => TokenKind::Else,
                    "while" => TokenKind::While,
                    "break" => TokenKind::Break,
                    "continue" => TokenKind::Continue,
                    "defer" => TokenKind::Defer,
                    "unsafe" => TokenKind::Unsafe,
                    "extern" => TokenKind::Extern,
                    "union" => TokenKind::Union,
                    "const" => TokenKind::Const,
                    "match" => TokenKind::Match,
                    "return" => TokenKind::Return,
                    "assert" => TokenKind::Assert,
                    "mutate" => TokenKind::Mutate,
                    "true" => TokenKind::True,
                    "false" => TokenKind::False,
                    _ => TokenKind::Ident(word.to_string()),
                };
                tokens.push(Token {
                    kind,
                    span: mk_span(start, i, line, scol),
                });
            }
            '\'' => {
                let start = i;
                let scol = col;
                i += 1;
                col += 1;
                let name_start = i;
                if i < bytes.len() && ((bytes[i] as char).is_ascii_alphabetic() || bytes[i] == b'_') {
                    while i < bytes.len() {
                        let c = bytes[i] as char;
                        if c.is_ascii_alphanumeric() || c == '_' {
                            i += 1;
                            col += 1;
                        } else {
                            break;
                        }
                    }
                    let lbl = src[name_start..i].to_string();
                    tokens.push(Token {
                        kind: TokenKind::Label(lbl),
                        span: mk_span(start, i, line, scol),
                    });
                } else {
                    return Err(ParseError {
                        message: "expected loop label identifier after `'` (for byte literals use `b'...'`)".into(),
                        span: mk_span(start, i, line, scol),
                    });
                }
            }
            _ => {
                let start = i;
                let scol = col;
                let rem = &src[i..];
                let (kind, len) = if rem.starts_with("...") {
                    (TokenKind::DotDotDot, 3)
                } else if rem.starts_with("..=") {
                    (TokenKind::DotDotEq, 3)
                } else if rem.starts_with("<<=") {
                    (TokenKind::ShlEq, 3)
                } else if rem.starts_with(">>=") {
                    (TokenKind::ShrEq, 3)
                } else if rem.starts_with("..") {
                    (TokenKind::DotDot, 2)
                } else if rem.starts_with("<<") {
                    (TokenKind::Shl, 2)
                } else if rem.starts_with(">>") {
                    (TokenKind::Shr, 2)
                } else if rem.starts_with("??") {
                    (TokenKind::QuestionQuestion, 2)
                } else if rem.starts_with("==") {
                    (TokenKind::EqEq, 2)
                } else if rem.starts_with("!=") {
                    (TokenKind::BangEq, 2)
                } else if rem.starts_with("<=") {
                    (TokenKind::Le, 2)
                } else if rem.starts_with(">=") {
                    (TokenKind::Ge, 2)
                } else if rem.starts_with("&&") {
                    (TokenKind::AmpAmp, 2)
                } else if rem.starts_with("||") {
                    (TokenKind::PipePipe, 2)
                } else if rem.starts_with("=>") {
                    (TokenKind::FatArrow, 2)
                } else if rem.starts_with("++") {
                    (TokenKind::PlusPlus, 2)
                } else if rem.starts_with("+=") {
                    (TokenKind::PlusEq, 2)
                } else if rem.starts_with("-=") {
                    (TokenKind::MinusEq, 2)
                } else if rem.starts_with("*=") {
                    (TokenKind::StarEq, 2)
                } else if rem.starts_with("/=") {
                    (TokenKind::SlashEq, 2)
                } else if rem.starts_with("&=") {
                    (TokenKind::AmpEq, 2)
                } else if rem.starts_with("|=") {
                    (TokenKind::PipeEq, 2)
                } else if rem.starts_with("^=") {
                    (TokenKind::CaretEq, 2)
                } else {
                    match ch {
                        '(' => (TokenKind::LParen, 1),
                        ')' => (TokenKind::RParen, 1),
                        '{' => (TokenKind::LBrace, 1),
                        '}' => (TokenKind::RBrace, 1),
                        '[' => (TokenKind::LBracket, 1),
                        ']' => (TokenKind::RBracket, 1),
                        ',' => (TokenKind::Comma, 1),
                        ';' => (TokenKind::Semi, 1),
                        ':' => (TokenKind::Colon, 1),
                        '.' => (TokenKind::Dot, 1),
                        '~' => (TokenKind::Tilde, 1),
                        '?' => (TokenKind::Question, 1),
                        '@' => (TokenKind::At, 1),
                        '=' => (TokenKind::Eq, 1),
                        '!' => (TokenKind::Bang, 1),
                        '<' => (TokenKind::Lt, 1),
                        '>' => (TokenKind::Gt, 1),
                        '+' => (TokenKind::Plus, 1),
                        '-' => (TokenKind::Minus, 1),
                        '*' => (TokenKind::Star, 1),
                        '/' => (TokenKind::Slash, 1),
                        '%' => (TokenKind::Percent, 1),
                        '&' => (TokenKind::Amp, 1),
                        '|' => (TokenKind::Pipe, 1),
                        '^' => (TokenKind::Caret, 1),
                        other => {
                            return Err(ParseError {
                                message: format!("unexpected character `{}`", other),
                                span: mk_span(start, start + 1, line, scol),
                            });
                        }
                    }
                };
                i += len;
                col += len;
                tokens.push(Token {
                    kind,
                    span: mk_span(start, i, line, scol),
                });
            }
        }
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: mk_span(i, i, line, col),
    });
    Ok(tokens)
}

fn strip_trailing_closing_indent(s: &str) -> &str {
    // Strip the final `\n` (or `\r\n`) plus any horizontal whitespace (` ` / `\t`) on the
    // closing `"""` line, matching Swift / Kotlin / Java Text Blocks semantics so indented
    // closing delimiters do not leave a spurious trailing `\n`.
    let no_hws = s.trim_end_matches(|c| c == ' ' || c == '\t');
    if let Some(before_nl) = no_hws.strip_suffix('\n') {
        before_nl.strip_suffix('\r').unwrap_or(before_nl)
    } else {
        s
    }
}

fn dedent_multiline(s: &str) -> String {
    let min_indent = s
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.bytes().take_while(|&b| b == b' ' || b == b'\t').count())
        .min()
        .unwrap_or(0);
    if min_indent == 0 {
        return s.to_string();
    }
    s.lines()
        .map(|l| {
            if l.len() >= min_indent && l.bytes().take(min_indent).all(|b| b == b' ' || b == b'\t') {
                &l[min_indent..]
            } else {
                l.trim_start()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}
