//! Canonical Language Syntax Inventory (Single Source of Truth for LSP, VS Code TextMate grammar,
//! semantic tokens, completion, and automated drift/completeness auditing).
//!
//! Compile-time guarantee (`#![deny(unreachable_patterns)]`):
//! Every keyword `TokenKind` and every `ScalarKind` MUST be matched exhaustively without `_ =>`
//! wildcards so adding a new keyword or scalar type to `taut-syntax` fails to compile until it is
//! registered here (which then automatically enforces coverage in `taut lsp` and VS Code!).

#![deny(unreachable_patterns)]

use crate::layout::ScalarKind;
use crate::lexer::TokenKind;

/// Maps every `TokenKind` exhaustively to its canonical keyword spelling (if it is a core keyword).
/// Adding a new `TokenKind` variant to `lexer.rs` will fail to compile here until classified!
pub const fn token_kind_keyword(tok: &TokenKind) -> Option<&'static str> {
    match tok {
        TokenKind::Import => Some("import"),
        TokenKind::As => Some("as"),
        TokenKind::Pub => Some("pub"),
        TokenKind::Type => Some("type"),
        TokenKind::Record => Some("record"),
        TokenKind::Enum => Some("enum"),
        TokenKind::Interface => Some("interface"),
        TokenKind::Impl => Some("impl"),
        TokenKind::For => Some("for"),
        TokenKind::In => Some("in"),
        TokenKind::Dyn => Some("dyn"),
        TokenKind::Fn => Some("fn"),
        TokenKind::Pure => Some("pure"),
        TokenKind::Async => Some("async"),
        TokenKind::Await => Some("await"),
        TokenKind::Inout => Some("inout"),
        TokenKind::Comptime => Some("comptime"),
        TokenKind::Where => Some("where"),
        TokenKind::Let => Some("let"),
        TokenKind::Var => Some("var"),
        TokenKind::If => Some("if"),
        TokenKind::Else => Some("else"),
        TokenKind::While => Some("while"),
        TokenKind::Break => Some("break"),
        TokenKind::Continue => Some("continue"),
        TokenKind::Defer => Some("defer"),
        TokenKind::Unsafe => Some("unsafe"),
        TokenKind::Extern => Some("extern"),
        TokenKind::Union => Some("union"),
        TokenKind::Const => Some("const"),
        TokenKind::Match => Some("match"),
        TokenKind::Return => Some("return"),
        TokenKind::Assert => Some("assert"),
        TokenKind::Mutate => Some("mutate"),
        TokenKind::True => Some("true"),
        TokenKind::False => Some("false"),
        // Non-keyword tokens explicitly enumerated so new keywords can never slip past a wildcard:
        TokenKind::Ident(_)
        | TokenKind::Int(_)
        | TokenKind::Float(_)
        | TokenKind::Str(_)
        | TokenKind::FStr(_)
        | TokenKind::CStr(_)
        | TokenKind::ByteStr(_)
        | TokenKind::Label(_)
        | TokenKind::LParen
        | TokenKind::RParen
        | TokenKind::LBrace
        | TokenKind::RBrace
        | TokenKind::LBracket
        | TokenKind::RBracket
        | TokenKind::Comma
        | TokenKind::Semi
        | TokenKind::Colon
        | TokenKind::Dot
        | TokenKind::DotDot
        | TokenKind::DotDotEq
        | TokenKind::DotDotDot
        | TokenKind::Tilde
        | TokenKind::Question
        | TokenKind::QuestionQuestion
        | TokenKind::At
        | TokenKind::Eq
        | TokenKind::EqEq
        | TokenKind::BangEq
        | TokenKind::Bang
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge
        | TokenKind::Plus
        | TokenKind::PlusPlus
        | TokenKind::PlusEq
        | TokenKind::Minus
        | TokenKind::MinusEq
        | TokenKind::Star
        | TokenKind::StarEq
        | TokenKind::Slash
        | TokenKind::SlashEq
        | TokenKind::Percent
        | TokenKind::Amp
        | TokenKind::AmpEq
        | TokenKind::AmpAmp
        | TokenKind::Pipe
        | TokenKind::PipeEq
        | TokenKind::PipePipe
        | TokenKind::Caret
        | TokenKind::CaretEq
        | TokenKind::Shl
        | TokenKind::ShlEq
        | TokenKind::Shr
        | TokenKind::ShrEq
        | TokenKind::FatArrow
        | TokenKind::Newline
        | TokenKind::Eof => None,
    }
}

/// Exhaustive canonical type name for every `ScalarKind`.
pub const fn scalar_kind_canonical_name(sk: ScalarKind) -> &'static str {
    match sk {
        ScalarKind::I8 => "Int8",
        ScalarKind::I16 => "Int16",
        ScalarKind::I32 => "Int32",
        ScalarKind::I64 => "Int64",
        ScalarKind::U8 => "UInt8",
        ScalarKind::U16 => "UInt16",
        ScalarKind::U32 => "UInt32",
        ScalarKind::U64 => "UInt64",
        ScalarKind::F16 => "Float16",
        ScalarKind::BF16 => "BFloat16",
        ScalarKind::F32 => "Float32",
        ScalarKind::F64 => "Float64",
    }
}

/// All 36 core lexer keywords (must stay 1:1 with `token_kind_keyword`).
pub const CORE_KEYWORDS: &[&str] = &[
    "import", "as", "pub", "type", "record", "enum", "interface", "impl", "for", "in", "dyn",
    "fn", "pure", "async", "await", "inout", "comptime", "where", "let", "var", "if", "else",
    "while", "break", "continue", "defer", "unsafe", "extern", "union", "const", "match",
    "return", "assert", "mutate", "true", "false",
];

/// Contextual & contract/meta keywords recognized by the parser.
pub const CONTEXTUAL_KEYWORDS: &[&str] = &[
    "macro",
    "attr",
    "quote",
    "unquote",
    "unquote_ident",
    "pack_bits",
    "phase",
    "discard",
    "linear",
    "static",
    "test",
    "by",
    "proof",
    "evolve",
    "requires",
    "ensures",
    "invariant",
    "decreases",
    "result",
    "old",
    "forall",
    "exists",
];

/// Ghost-modifier contextual keywords (highlighted with `ghost` semantic token modifier).
pub const GHOST_KEYWORDS: &[&str] = &["ghost", "lemma"];

/// Built-in primitive, SIMD, container, concurrency, tensor, and ghost types.
pub const BUILTIN_TYPES: &[&str] = &[
    // Primitives & C FFI scalars
    "Int", "Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32", "UInt64", "Byte",
    "ISize", "USize", "CInt", "CUInt", "CChar", "CSize", "CVoid", "Float", "Float16", "BFloat16",
    "Float32", "Float64", "Bool", "Text", "Bytes", "BytesSlice", "Unit", "Any",
    // Containers, pointers, concurrency & ghost collections
    "List", "Map", "Option", "Result", "Store", "Handle", "Channel", "Mutex", "AtomicInt", "Ptr",
    "MutPtr", "CStr", "Thread", "Future", "Weak", "Cell", "Slice", "GhostSeq", "GhostMap",
    "GhostSet", "GhostMultiset",
    // SIMD & Tensor
    "Float16x8", "Float32x4", "Float32x8", "Float64x4", "Int32x4", "Int64x4", "UInt8x16",
    "Tensor", "Matrix", "Tensor3D", "Tensor4D", "Shape",
];

/// First-class systems layout, thread-locality, and bare-metal codegen domain attributes (`Wave 7A`).
pub const SYSTEMS_DOMAIN_ATTRS: &[&str] = &[
    "mem.align",
    "mem.packed",
    "mem.thread_local",
    "codegen.musttail",
    "codegen.link_section",
    "codegen.naked",
    "codegen.used",
];

pub fn is_any_keyword(word: &str) -> bool {
    CORE_KEYWORDS.contains(&word)
        || CONTEXTUAL_KEYWORDS.contains(&word)
        || GHOST_KEYWORDS.contains(&word)
}
