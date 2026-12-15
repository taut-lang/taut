//! Sandboxed `@embed(...)` static `.rodata` asset loader (`Feature B`).
//!
//! Resolves `@embed("relative/path.bin")` (`const NAME Span[UInt8]`) and
//! `@embed("relative/dir/")` (`const NAME EmbedDir`) strictly inside the declaring
//! `.taut` file's package directory:
//!   - Rejects absolute paths, `..` traversal components, NUL bytes, escaping symlinks,
//!     and symlink cycles fail-closed (`E0870`).
//!   - Enforces file & total byte caps and missing/unreadable asset errors fail-closed (`E0871`).
//!   - Rejects invalid attribute syntax, non-`const` attachments, and type mismatches (`E0872`).
//!   - Desugars single files directly to `D-55` `ExprKind::ByteStr` (static `.rodata`, 0 SRAM)
//!     and directories to sorted deterministic `.rodata` byte spans on `@ffi.repr(C) EmbedDir`
//!     with zero heap allocations on `@mem.no_heap` / `@verify.checkfree` / freestanding targets.
//!   - Records sorted `(file_id, rel_posix_path, sha256_hex)` into `Program.embedded_assets`
//!     so every incremental cache and `.tautmeta` invalidates fail-closed on any asset edit.

use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};
use taut_syntax::*;

pub const MAX_EMBED_FILE_BYTES: u64 = 16 * 1024 * 1024;
pub const MAX_EMBED_TOTAL_BYTES: u64 = 64 * 1024 * 1024;
pub const MAX_EMBED_DIR_ENTRIES: usize = 4096;

struct EmbeddedDirEntry {
    rel_posix: String,
    bytes: Vec<u8>,
}

struct EmbeddedDirSpec {
    id: i64,
    entries: Vec<EmbeddedDirEntry>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

fn push_diag(
    prog: &mut Program,
    code: &str,
    message: impl Into<String>,
    span: Span,
    notes: Vec<String>,
) {
    prog.comptime_diagnostics.push(ComptimeDiagnostic {
        code: code.to_string(),
        message: message.into(),
        span,
        notes,
    });
}

fn is_span_u8_ty(ty: &TypeExpr) -> bool {
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "Span" && args.len() == 1 {
            if let TypeExpr::Named {
                name: elem,
                args: eargs,
                ..
            } = &args[0]
            {
                return eargs.is_empty() && matches!(elem.as_str(), "UInt8" | "Byte");
            }
        }
    }
    false
}

fn is_embed_dir_ty(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named { name, args, .. } if name == "EmbedDir" && args.is_empty())
}

/// Validates syntactic sandbox rules on an `@embed("...")` relative path string.
/// Returns normalized POSIX relative segments (without trailing slash) on success.
fn validate_embed_rel_path(raw: &str) -> Result<Vec<String>, String> {
    if raw.is_empty() || raw.trim().is_empty() {
        return Err("`@embed` path cannot be empty".into());
    }
    if raw.contains('\0') {
        return Err("`@embed` path contains forbidden NUL byte".into());
    }
    if raw.starts_with('/') || raw.starts_with('\\') {
        return Err(format!(
            "`@embed` security violation: absolute path `{}` is forbidden (must be relative to the package directory)",
            raw
        ));
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Err(format!(
            "`@embed` security violation: drive-prefixed absolute path `{}` is forbidden",
            raw
        ));
    }
    if Path::new(raw).is_absolute() {
        return Err(format!(
            "`@embed` security violation: absolute path `{}` is forbidden",
            raw
        ));
    }

    let mut segments = Vec::new();
    for seg in raw.split(['/', '\\']) {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return Err(format!(
                "`@embed` security violation: parent traversal `..` in `{}` is forbidden",
                raw
            ));
        }
        segments.push(seg.to_string());
    }

    // Cross-check with `std::path::Path::components()` for platform prefix/root/parent components.
    for comp in Path::new(raw).components() {
        match comp {
            Component::Normal(_) | Component::CurDir => {}
            Component::ParentDir => {
                return Err(format!(
                    "`@embed` security violation: parent traversal `..` in `{}` is forbidden",
                    raw
                ));
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "`@embed` security violation: absolute/root path `{}` is forbidden",
                    raw
                ));
            }
        }
    }

    if segments.is_empty() {
        return Err(format!(
            "`@embed` path `{}` must name a file or subdirectory inside the package directory",
            raw
        ));
    }
    Ok(segments)
}

fn verify_within_sandbox(
    path: &Path,
    sandbox_root_canon: &Path,
    raw_display: &str,
) -> Result<(PathBuf, fs::Metadata), (&'static str, String)> {
    // Check existence via symlink_metadata first so missing paths report E0871 distinctly.
    if let Err(e) = fs::symlink_metadata(path) {
        return Err((
            "E0871",
            format!("`@embed` asset `{}` not found or unreadable: {}", raw_display, e),
        ));
    }
    let canon = fs::canonicalize(path).map_err(|e| {
        (
            "E0870",
            format!(
                "`@embed` security violation: failed to canonicalize `{}` (broken or escaping symlink): {}",
                raw_display, e
            ),
        )
    })?;
    if !canon.starts_with(sandbox_root_canon) {
        return Err((
            "E0870",
            format!(
                "`@embed` security violation: `{}` resolves to `{}` outside package sandbox `{}`",
                raw_display,
                canon.display(),
                sandbox_root_canon.display()
            ),
        ));
    }
    let meta = fs::metadata(&canon).map_err(|e| {
        (
            "E0871",
            format!("`@embed` asset `{}` metadata unreadable: {}", raw_display, e),
        )
    })?;
    Ok((canon, meta))
}

#[allow(clippy::too_many_arguments)]
fn walk_embed_dir_recursive(
    dir_canon: &Path,
    prefix_posix: &str,
    sandbox_root_canon: &Path,
    raw_root_display: &str,
    visited_dirs: &mut BTreeSet<PathBuf>,
    total_bytes: &mut u64,
    out: &mut Vec<(String, Vec<u8>, String)>,
) -> Result<(), (&'static str, String)> {
    let rd = fs::read_dir(dir_canon).map_err(|e| {
        (
            "E0871",
            format!("`@embed` failed to read directory `{}`: {}", raw_root_display, e),
        )
    })?;
    let mut children: Vec<(String, PathBuf)> = Vec::new();
    for ent in rd {
        let ent = ent.map_err(|e| {
            (
                "E0871",
                format!("`@embed` failed reading entry in `{}`: {}", raw_root_display, e),
            )
        })?;
        let fname = ent.file_name();
        let Some(name_str) = fname.to_str() else {
            return Err((
                "E0871",
                format!(
                    "`@embed` directory `{}` contains non-UTF-8 filename `{:?}`",
                    raw_root_display, fname
                ),
            ));
        };
        children.push((name_str.to_string(), ent.path()));
    }
    // Sort deterministically by filename before descending.
    children.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, child_path) in children {
        let rel_posix = if prefix_posix.is_empty() {
            name.clone()
        } else {
            format!("{}/{}", prefix_posix, name)
        };
        let (child_canon, meta) =
            verify_within_sandbox(&child_path, sandbox_root_canon, &rel_posix)?;
        if meta.is_dir() {
            if !visited_dirs.insert(child_canon.clone()) {
                return Err((
                    "E0870",
                    format!(
                        "`@embed` security violation: symlink cycle detected at `{}` inside `{}`",
                        rel_posix, raw_root_display
                    ),
                ));
            }
            walk_embed_dir_recursive(
                &child_canon,
                &rel_posix,
                sandbox_root_canon,
                raw_root_display,
                visited_dirs,
                total_bytes,
                out,
            )?;
            visited_dirs.remove(&child_canon);
        } else if meta.is_file() {
            if out.len() >= MAX_EMBED_DIR_ENTRIES {
                return Err((
                    "E0871",
                    format!(
                        "`@embed` directory `{}` exceeds maximum of {} embedded entries",
                        raw_root_display, MAX_EMBED_DIR_ENTRIES
                    ),
                ));
            }
            let flen = meta.len();
            if flen > MAX_EMBED_FILE_BYTES {
                return Err((
                    "E0871",
                    format!(
                        "`@embed` file `{}` ({} bytes) exceeds per-file cap of {} bytes",
                        rel_posix, flen, MAX_EMBED_FILE_BYTES
                    ),
                ));
            }
            let new_total = total_bytes.saturating_add(flen);
            if new_total > MAX_EMBED_TOTAL_BYTES {
                return Err((
                    "E0871",
                    format!(
                        "`@embed` total embedded size ({} bytes) exceeds cap of {} bytes",
                        new_total, MAX_EMBED_TOTAL_BYTES
                    ),
                ));
            }
            let bytes = fs::read(&child_canon).map_err(|e| {
                (
                    "E0871",
                    format!("`@embed` failed to read `{}`: {}", rel_posix, e),
                )
            })?;
            if bytes.len() as u64 > MAX_EMBED_FILE_BYTES {
                return Err((
                    "E0871",
                    format!(
                        "`@embed` file `{}` ({} bytes) exceeds per-file cap of {} bytes",
                        rel_posix,
                        bytes.len(),
                        MAX_EMBED_FILE_BYTES
                    ),
                ));
            }
            *total_bytes = total_bytes.saturating_add(bytes.len() as u64);
            let sha = sha256_hex(&bytes);
            out.push((rel_posix, bytes, sha));
        } else {
            return Err((
                "E0871",
                format!(
                    "`@embed` entry `{}` is neither a regular file nor a directory",
                    rel_posix
                ),
            ));
        }
    }
    Ok(())
}

fn attr_is_embed(a: &Attr) -> bool {
    a.name == "embed"
}

fn check_non_const_embed_attrs(prog: &mut Program) {
    let mut bad_spans: Vec<(Span, &'static str)> = Vec::new();
    for item in &prog.items {
        let (attrs, kind_str) = match item {
            Item::Fn(f) => (&f.attrs, "fn"),
            Item::Record(r) => (&r.attrs, "record"),
            Item::Enum(e) => (&e.attrs, "enum"),
            Item::Interface(i) => (&i.attrs, "trait"),
            Item::Impl(im) => (&im.attrs, "impl"),
            Item::TypeAlias(t) => (&t.attrs, "type"),
            Item::ExternFn(ef) => (&ef.attrs, "extern fn"),
            Item::Bitfield(bf) => (&bf.attrs, "bitfield"),
            Item::Union(u) => (&u.attrs, "union"),
            _ => continue,
        };
        for a in attrs {
            if attr_is_embed(a) {
                bad_spans.push((a.span, kind_str));
            }
        }
    }
    for (sp, kind_str) in bad_spans {
        push_diag(
            prog,
            "E0872",
            format!(
                "`@embed` is only supported on immutable `const` declarations (not `{}`)",
                kind_str
            ),
            sp,
            vec!["declare `@embed(\"path.bin\") const DATA Span[UInt8]` or `@embed(\"dir/\") const ASSETS EmbedDir`".into()],
        );
    }
}

fn mk_span_ty(sp: Span) -> TypeExpr {
    TypeExpr::Named {
        name: "Span".into(),
        version: None,
        args: vec![TypeExpr::Named {
            name: "UInt8".into(),
            version: None,
            args: Vec::new(),
            span: sp,
        }],
        span: sp,
    }
}

fn mk_named_ty(name: &str, sp: Span) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: sp,
    }
}

fn mk_opt_span_ty(sp: Span) -> TypeExpr {
    TypeExpr::Named {
        name: "Option".into(),
        version: None,
        args: vec![mk_span_ty(sp)],
        span: sp,
    }
}

fn mk_attr(name: &str, args: Vec<AttrArg>, sp: Span) -> Attr {
    let source_name = if name.contains('.') {
        Some(name.to_string())
    } else {
        None
    };
    Attr {
        name: name.to_string(),
        source_name,
        args,
        span: sp,
    }
}

fn mk_ident(name: &str, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Ident(name.to_string()),
        span: sp,
        id: Default::default(),
    }
}

fn mk_int(v: i64, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Int(v),
        span: sp,
        id: Default::default(),
    }
}

fn mk_bytestr(bytes: Vec<u8>, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::ByteStr(bytes),
        span: sp,
        id: Default::default(),
    }
}

fn mk_some(val: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(mk_ident("Some", sp)),
            args: vec![CallArg {
                name: None,
                value: val,
            }],
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_field(base: &str, field: &str, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Field {
            target: Box::new(mk_ident(base, sp)),
            field: field.to_string(),
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_bin(op: BinOp, left: Expr, right: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_embed_dir_val(id: i64, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(Expr {
                kind: ExprKind::Field {
                    target: Box::new(mk_ident("EmbedDir", sp)),
                    field: "from".into(),
                },
                span: sp,
                id: Default::default(),
            }),
            args: vec![CallArg {
                name: None,
                value: mk_int(id, sp),
            }],
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_self_raw(sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(mk_field("self", "raw", sp)),
            args: Vec::new(),
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_self_len(sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(mk_field("self", "len", sp)),
            args: Vec::new(),
        },
        span: sp,
        id: Default::default(),
    }
}

fn synthesize_embed_dir_items(dirs: &[EmbeddedDirSpec]) -> Vec<Item> {
    let sp = Span::default(); // file_id = 0 -> universally visible across all packages!
    let mut items = Vec::new();

    // 1. Zero-byte runtime nominal handle (`D-54`): `@distinct @derive(Eq) pub type EmbedDir = Int`
    //    Pass 4.4 erases `EmbedDir` completely to a raw machine `i64` register (0 heap, 0 stack).
    if let Ok(parsed) = parse_with_file_id(
        "@distinct\n@derive(Eq)\npub type EmbedDir = Int\n",
        0,
    ) {
        items.extend(parsed.items);
    }

    // 2. `@mem.no_heap @verify.checkfree pure fn __embed_span_eq(a Span[UInt8], b Span[UInt8]) Bool`
    if let Ok(mut parsed) = parse_with_file_id(
        r#"@inline
@mem.no_heap
@verify.checkfree
pub pure fn __embed_span_eq(a Span[UInt8], b Span[UInt8]) Bool {
    if a.len() != b.len() {
        return false
    }
    var i = 0
    while i < a.len()
        invariant 0 <= i && i <= a.len() && a.len() == b.len()
        decreases a.len() - i
    {
        if a[i] != b[i] {
            return false
        }
        i = i + 1
    }
    true
}
"#,
        0,
    ) {
        for item in &mut parsed.items {
            if let Item::Fn(f) = item {
                for attr in &mut f.attrs {
                    if attr.name.contains('.') && attr.source_name.is_none() {
                        attr.source_name = Some(attr.name.clone());
                    }
                }
            }
        }
        items.extend(parsed.items);
    }

    // 3. Methods on `impl EmbedDir`
    let no_heap_checkfree = vec![
        mk_attr("inline", Vec::new(), sp),
        mk_attr("mem.no_heap", Vec::new(), sp),
        mk_attr("verify.checkfree", Vec::new(), sp),
    ];
    let self_param = ParamDecl {
        is_inout: false,
        is_comptime: false,
        is_variadic: false,
        name: "self".into(),
        ty: mk_named_ty("EmbedDir", sp),
        predicate: None,
        default: None,
        span: sp,
    };

    // 3a. `len(self) Int`
    let mut len_arms = Vec::new();
    let mut len_ensures = vec![mk_bin(BinOp::Ge, mk_ident("result", sp), mk_int(0, sp), sp)];
    for d in dirs {
        let cnt = d.entries.len() as i64;
        len_arms.push(MatchArm {
            patterns: vec![Pattern::Int(d.id, sp)],
            guard: None,
            body: mk_int(cnt, sp),
            span: sp,
        });
        len_ensures.push(mk_bin(
            BinOp::Implies,
            mk_bin(BinOp::Eq, mk_self_raw(sp), mk_int(d.id, sp), sp),
            mk_bin(BinOp::Eq, mk_ident("result", sp), mk_int(cnt, sp), sp),
            sp,
        ));
    }
    len_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(sp)],
        guard: None,
        body: mk_int(0, sp),
        span: sp,
    });
    let fn_len = FnDecl {
        attrs: no_heap_checkfree.clone(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: "len".into(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        params: vec![self_param.clone()],
        ret_ty: Some(mk_named_ty("Int", sp)),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: len_ensures,
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(mk_self_raw(sp)),
                    arms: len_arms,
                },
                span: sp,
                id: Default::default(),
            })),
            span: sp,
        },
        span: sp,
    };

    // 3b. `is_empty(self) Bool`
    let fn_is_empty = FnDecl {
        attrs: no_heap_checkfree.clone(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: "is_empty".into(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        params: vec![self_param.clone()],
        ret_ty: Some(mk_named_ty("Bool", sp)),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(mk_bin(
                BinOp::Eq,
                mk_self_len(sp),
                mk_int(0, sp),
                sp,
            ))),
            span: sp,
        },
        span: sp,
    };

    // 3c. `find_bytes(self, path Span[UInt8]) Int` (`@mem.no_heap @verify.checkfree`)
    let mut find_arms = Vec::new();
    for d in dirs {
        let mut stmts = Vec::new();
        for (idx, ent) in d.entries.iter().enumerate() {
            let eq_call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(mk_ident("__embed_span_eq", sp)),
                    args: vec![
                        CallArg {
                            name: None,
                            value: mk_ident("path", sp),
                        },
                        CallArg {
                            name: None,
                            value: mk_bytestr(ent.rel_posix.as_bytes().to_vec(), sp),
                        },
                    ],
                },
                span: sp,
                id: Default::default(),
            };
            stmts.push(Stmt::Expr {
                expr: Expr {
                    kind: ExprKind::If {
                        cond: Box::new(eq_call),
                        then_block: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(mk_int(idx as i64, sp)),
                                span: sp,
                            }],
                            tail: None,
                            span: sp,
                        },
                        else_branch: None,
                    },
                    span: sp,
                    id: Default::default(),
                },
                is_discard: false,
                span: sp,
            });
        }
        find_arms.push(MatchArm {
            patterns: vec![Pattern::Int(d.id, sp)],
            guard: None,
            body: Expr {
                kind: ExprKind::Block(Block {
                    stmts,
                    tail: Some(Box::new(mk_int(-1, sp))),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            },
            span: sp,
        });
    }
    find_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(sp)],
        guard: None,
        body: mk_int(-1, sp),
        span: sp,
    });
    let fn_find_bytes = FnDecl {
        attrs: no_heap_checkfree.clone(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: "find_bytes".into(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        params: vec![
            self_param.clone(),
            ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: "path".into(),
                ty: mk_span_ty(sp),
                predicate: None,
                default: None,
                span: sp,
            },
        ],
        ret_ty: Some(mk_named_ty("Int", sp)),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: vec![mk_bin(BinOp::Ge, mk_ident("result", sp), mk_int(-1, sp), sp)],
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(mk_self_raw(sp)),
                    arms: find_arms,
                },
                span: sp,
                id: Default::default(),
            })),
            span: sp,
        },
        span: sp,
    };

    // 3d & 3e. `name_at(self, idx Int) Span[UInt8]` & `data_at(self, idx Int) Span[UInt8]`
    let build_indexed_span_fn = |fname: &str, use_data: bool| -> FnDecl {
        let mut outer_arms = Vec::new();
        for d in dirs {
            let mut idx_arms = Vec::new();
            for (idx, ent) in d.entries.iter().enumerate() {
                let bytes = if use_data {
                    ent.bytes.clone()
                } else {
                    ent.rel_posix.as_bytes().to_vec()
                };
                idx_arms.push(MatchArm {
                    patterns: vec![Pattern::Int(idx as i64, sp)],
                    guard: None,
                    body: mk_bytestr(bytes, sp),
                    span: sp,
                });
            }
            idx_arms.push(MatchArm {
                patterns: vec![Pattern::Wildcard(sp)],
                guard: None,
                body: mk_bytestr(Vec::new(), sp),
                span: sp,
            });
            outer_arms.push(MatchArm {
                patterns: vec![Pattern::Int(d.id, sp)],
                guard: None,
                body: Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(mk_ident("idx", sp)),
                        arms: idx_arms,
                    },
                    span: sp,
                    id: Default::default(),
                },
                span: sp,
            });
        }
        outer_arms.push(MatchArm {
            patterns: vec![Pattern::Wildcard(sp)],
            guard: None,
            body: mk_bytestr(Vec::new(), sp),
            span: sp,
        });
        FnDecl {
            attrs: no_heap_checkfree.clone(),
            is_pub: true,
            is_pub_pkg: false,
            is_pure: true,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: fname.to_string(),
            type_params: Vec::new(),
            type_param_bounds: Default::default(),
            type_param_where: Default::default(),
            params: vec![
                self_param.clone(),
                ParamDecl {
                    is_inout: false,
                    is_comptime: false,
                    is_variadic: false,
                    name: "idx".into(),
                    ty: mk_named_ty("Int", sp),
                    predicate: None,
                    default: None,
                    span: sp,
                },
            ],
            ret_ty: Some(mk_span_ty(sp)),
            effects: Vec::new(),
            requires: vec![mk_bin(
                BinOp::And,
                mk_bin(BinOp::Le, mk_int(0, sp), mk_ident("idx", sp), sp),
                mk_bin(BinOp::Lt, mk_ident("idx", sp), mk_self_len(sp), sp),
                sp,
            )],
            ensures: Vec::new(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: Some(Box::new(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(mk_self_raw(sp)),
                        arms: outer_arms,
                    },
                    span: sp,
                    id: Default::default(),
                })),
                span: sp,
            },
            span: sp,
        }
    };
    let fn_name_at = build_indexed_span_fn("name_at", false);
    let fn_data_at = build_indexed_span_fn("data_at", true);

    // 3f. `get_bytes(self, path Span[UInt8]) Option[Span[UInt8]]`
    let mut get_bytes_arms = Vec::new();
    for d in dirs {
        let mut stmts = Vec::new();
        for ent in &d.entries {
            let eq_call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(mk_ident("__embed_span_eq", sp)),
                    args: vec![
                        CallArg {
                            name: None,
                            value: mk_ident("path", sp),
                        },
                        CallArg {
                            name: None,
                            value: mk_bytestr(ent.rel_posix.as_bytes().to_vec(), sp),
                        },
                    ],
                },
                span: sp,
                id: Default::default(),
            };
            stmts.push(Stmt::Expr {
                expr: Expr {
                    kind: ExprKind::If {
                        cond: Box::new(eq_call),
                        then_block: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(mk_some(mk_bytestr(ent.bytes.clone(), sp), sp)),
                                span: sp,
                            }],
                            tail: None,
                            span: sp,
                        },
                        else_branch: None,
                    },
                    span: sp,
                    id: Default::default(),
                },
                is_discard: false,
                span: sp,
            });
        }
        get_bytes_arms.push(MatchArm {
            patterns: vec![Pattern::Int(d.id, sp)],
            guard: None,
            body: Expr {
                kind: ExprKind::Block(Block {
                    stmts,
                    tail: Some(Box::new(mk_ident("None", sp))),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            },
            span: sp,
        });
    }
    get_bytes_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(sp)],
        guard: None,
        body: mk_ident("None", sp),
        span: sp,
    });
    let fn_get_bytes = FnDecl {
        attrs: Vec::new(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: "get_bytes".into(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        params: vec![
            self_param.clone(),
            ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: "path".into(),
                ty: mk_span_ty(sp),
                predicate: None,
                default: None,
                span: sp,
            },
        ],
        ret_ty: Some(mk_opt_span_ty(sp)),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(mk_self_raw(sp)),
                    arms: get_bytes_arms,
                },
                span: sp,
                id: Default::default(),
            })),
            span: sp,
        },
        span: sp,
    };

    // 3g. `get(self, path Text) Option[Span[UInt8]]`
    let mut get_text_arms = Vec::new();
    for d in dirs {
        let mut p_arms = Vec::new();
        for ent in &d.entries {
            p_arms.push(MatchArm {
                patterns: vec![Pattern::Str(ent.rel_posix.clone(), sp)],
                guard: None,
                body: mk_some(mk_bytestr(ent.bytes.clone(), sp), sp),
                span: sp,
            });
        }
        p_arms.push(MatchArm {
            patterns: vec![Pattern::Wildcard(sp)],
            guard: None,
            body: mk_ident("None", sp),
            span: sp,
        });
        get_text_arms.push(MatchArm {
            patterns: vec![Pattern::Int(d.id, sp)],
            guard: None,
            body: Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(mk_ident("path", sp)),
                    arms: p_arms,
                },
                span: sp,
                id: Default::default(),
            },
            span: sp,
        });
    }
    get_text_arms.push(MatchArm {
        patterns: vec![Pattern::Wildcard(sp)],
        guard: None,
        body: mk_ident("None", sp),
        span: sp,
    });
    let fn_get = FnDecl {
        attrs: Vec::new(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: "get".into(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        params: vec![
            self_param,
            ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: "path".into(),
                ty: mk_named_ty("Text", sp),
                predicate: None,
                default: None,
                span: sp,
            },
        ],
        ret_ty: Some(mk_opt_span_ty(sp)),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(mk_self_raw(sp)),
                    arms: get_text_arms,
                },
                span: sp,
                id: Default::default(),
            })),
            span: sp,
        },
        span: sp,
    };

    items.push(Item::Impl(ImplDecl {
        attrs: Vec::new(),
        type_params: Vec::new(),
        type_param_bounds: Default::default(),
        type_param_where: Default::default(),
        interface: None,
        target_ty: mk_named_ty("EmbedDir", sp),
        assoc_bindings: Vec::new(),
        methods: vec![
            fn_len,
            fn_is_empty,
            fn_find_bytes,
            fn_name_at,
            fn_data_at,
            fn_get_bytes,
            fn_get,
        ],
        span: sp,
    }));
    items
}

/// Resolves all sandboxed `@embed("...")` `const` declarations in `prog` before `expand_program()`.
/// All security violations (`E0870`), I/O & cap failures (`E0871`), and declaration errors (`E0872`)
/// are recorded fail-closed in `prog.comptime_diagnostics` with exact source spans.
pub fn resolve_embedded_assets(prog: &mut Program) {
    check_non_const_embed_attrs(prog);

    let mut total_bytes: u64 = 0;
    let mut embed_dirs: Vec<EmbeddedDirSpec> = Vec::new();
    let mut needs_embed_dir_type = false;
    let mut embedded_manifest: Vec<(u32, String, String)> = Vec::new();
    let mut diags: Vec<(&'static str, String, Span, Vec<String>)> = Vec::new();

    let source_files = prog.source_files.clone();

    for item in &mut prog.items {
        let Item::Const(c) = item else {
            continue;
        };
        let embed_attrs: Vec<Attr> = c.attrs.iter().filter(|a| attr_is_embed(a)).cloned().collect();
        if embed_attrs.is_empty() {
            continue;
        }
        let attr = &embed_attrs[0];
        let wants_dir_ty = is_embed_dir_ty(&c.ty);
        if wants_dir_ty {
            needs_embed_dir_type = true;
        }
        let set_fallback = |c: &mut ConstDecl, is_dir: bool| {
            let sp = c.value.span;
            c.value = if is_dir {
                mk_embed_dir_val(-1, sp)
            } else {
                mk_bytestr(Vec::new(), sp)
            };
        };

        if c.storage != StaticStorage::Const {
            diags.push((
                "E0872",
                "`@embed` is only supported on immutable `const` declarations".into(),
                attr.span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
            continue;
        }
        if embed_attrs.len() > 1 {
            diags.push((
                "E0872",
                format!("duplicate `@embed` attribute on const `{}`", c.name),
                embed_attrs[1].span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
            continue;
        }
        if attr.args.len() != 1 || attr.args[0].key.is_some() {
            diags.push((
                "E0872",
                "`@embed` expects exactly one relative path string literal argument (e.g. `@embed(\"assets/data.bin\")`)".into(),
                attr.span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
            continue;
        }
        let raw_path = match &attr.args[0].value.kind {
            ExprKind::Str(s) => s.clone(),
            _ => {
                diags.push((
                    "E0872",
                    "`@embed` argument must be a string literal path".into(),
                    attr.args[0].value.span,
                    Vec::new(),
                ));
                set_fallback(c, wants_dir_ty);
                continue;
            }
        };

        let segments = match validate_embed_rel_path(&raw_path) {
            Ok(segs) => segs,
            Err(msg) => {
                diags.push((
                    "E0870",
                    msg,
                    attr.span,
                    vec!["`@embed` paths must stay strictly inside the declaring file's package directory".into()],
                ));
                set_fallback(c, wants_dir_ty);
                continue;
            }
        };
        let rel_posix = segments.join("/");
        let trailing_slash = raw_path.ends_with('/') || raw_path.ends_with('\\');

        let Some(src_file) = source_files.get(c.span.file_id as usize) else {
            diags.push((
                "E0872",
                "`@embed` requires a file-backed `.taut` source module".into(),
                attr.span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
            continue;
        };
        if src_file.is_empty() || src_file.starts_with('<') {
            diags.push((
                "E0872",
                "`@embed` cannot resolve relative assets from in-memory source without a file path".into(),
                attr.span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
            continue;
        }
        let decl_dir = Path::new(src_file)
            .parent()
            .unwrap_or_else(|| Path::new("."));
        let decl_dir_canon = match fs::canonicalize(decl_dir) {
            Ok(d) => d,
            Err(e) => {
                diags.push((
                    "E0871",
                    format!(
                        "`@embed` failed to canonicalize package directory `{}`: {}",
                        decl_dir.display(),
                        e
                    ),
                    attr.span,
                    Vec::new(),
                ));
                set_fallback(c, wants_dir_ty);
                continue;
            }
        };

        let mut candidate = decl_dir_canon.clone();
        for seg in &segments {
            candidate.push(seg);
        }

        let (target_canon, meta) =
            match verify_within_sandbox(&candidate, &decl_dir_canon, &raw_path) {
                Ok(ok) => ok,
                Err((code, msg)) => {
                    diags.push((code, msg, attr.span, Vec::new()));
                    set_fallback(c, wants_dir_ty);
                    continue;
                }
            };

        if meta.is_file() {
            if trailing_slash {
                diags.push((
                    "E0872",
                    format!(
                        "`@embed(\"{}\")` uses trailing directory slash `/` but target is a regular file",
                        raw_path
                    ),
                    attr.span,
                    Vec::new(),
                ));
                set_fallback(c, wants_dir_ty);
                continue;
            }
            if !is_span_u8_ty(&c.ty) {
                diags.push((
                    "E0872",
                    format!(
                        "`@embed(\"{}\")` embeds a single file and requires type `Span[UInt8]`, found `{}`",
                        raw_path,
                        c.ty.display_name()
                    ),
                    c.ty.span(),
                    vec!["change the declaration to `const NAME Span[UInt8]`".into()],
                ));
                set_fallback(c, wants_dir_ty);
                continue;
            }
            let flen = meta.len();
            if flen > MAX_EMBED_FILE_BYTES {
                diags.push((
                    "E0871",
                    format!(
                        "`@embed(\"{}\")` size ({} bytes) exceeds per-file cap of {} bytes",
                        raw_path, flen, MAX_EMBED_FILE_BYTES
                    ),
                    attr.span,
                    Vec::new(),
                ));
                set_fallback(c, false);
                continue;
            }
            if total_bytes.saturating_add(flen) > MAX_EMBED_TOTAL_BYTES {
                diags.push((
                    "E0871",
                    format!(
                        "`@embed(\"{}\")` exceeds total embedded budget of {} bytes",
                        raw_path, MAX_EMBED_TOTAL_BYTES
                    ),
                    attr.span,
                    Vec::new(),
                ));
                set_fallback(c, false);
                continue;
            }
            let bytes = match fs::read(&target_canon) {
                Ok(b) => b,
                Err(e) => {
                    diags.push((
                        "E0871",
                        format!("`@embed(\"{}\")` failed to read file: {}", raw_path, e),
                        attr.span,
                        Vec::new(),
                    ));
                    set_fallback(c, false);
                    continue;
                }
            };
            if bytes.len() as u64 > MAX_EMBED_FILE_BYTES {
                diags.push((
                    "E0871",
                    format!(
                        "`@embed(\"{}\")` size ({} bytes) exceeds per-file cap of {} bytes",
                        raw_path,
                        bytes.len(),
                        MAX_EMBED_FILE_BYTES
                    ),
                    attr.span,
                    Vec::new(),
                ));
                set_fallback(c, false);
                continue;
            }
            total_bytes = total_bytes.saturating_add(bytes.len() as u64);
            let sha = sha256_hex(&bytes);
            embedded_manifest.push((c.span.file_id, rel_posix, sha));
            c.value = mk_bytestr(bytes, c.value.span);
        } else if meta.is_dir() {
            needs_embed_dir_type = true;
            if !wants_dir_ty {
                diags.push((
                    "E0872",
                    format!(
                        "`@embed(\"{}\")` embeds a directory and requires type `EmbedDir`, found `{}`",
                        raw_path,
                        c.ty.display_name()
                    ),
                    c.ty.span(),
                    vec!["change the declaration to `const NAME EmbedDir`".into()],
                ));
                set_fallback(c, false);
                continue;
            }
            let mut visited_dirs = BTreeSet::new();
            visited_dirs.insert(target_canon.clone());
            let mut walked: Vec<(String, Vec<u8>, String)> = Vec::new();
            if let Err((code, msg)) = walk_embed_dir_recursive(
                &target_canon,
                "",
                &decl_dir_canon,
                &raw_path,
                &mut visited_dirs,
                &mut total_bytes,
                &mut walked,
            ) {
                diags.push((code, msg, attr.span, Vec::new()));
                set_fallback(c, true);
                continue;
            }
            walked.sort_by(|a, b| a.0.cmp(&b.0));

            let mut dir_hasher = Sha256::new();
            dir_hasher.update(b"taut_embed_dir_v1:");
            let mut entries = Vec::with_capacity(walked.len());
            for (ent_rel, bytes, sha) in walked {
                dir_hasher.update(ent_rel.as_bytes());
                dir_hasher.update(b"=");
                dir_hasher.update(sha.as_bytes());
                dir_hasher.update(b"\n");
                embedded_manifest.push((
                    c.span.file_id,
                    format!("{}/{}", rel_posix, ent_rel),
                    sha,
                ));
                entries.push(EmbeddedDirEntry {
                    rel_posix: ent_rel,
                    bytes,
                });
            }
            let dir_sha = format!("{:x}", dir_hasher.finalize());
            embedded_manifest.push((c.span.file_id, format!("{}/", rel_posix), dir_sha));

            let dir_id = embed_dirs.len() as i64;
            embed_dirs.push(EmbeddedDirSpec {
                id: dir_id,
                entries,
            });
            c.value = mk_embed_dir_val(dir_id, c.value.span);
        } else {
            diags.push((
                "E0871",
                format!(
                    "`@embed(\"{}\")` target is neither a regular file nor a directory",
                    raw_path
                ),
                attr.span,
                Vec::new(),
            ));
            set_fallback(c, wants_dir_ty);
        }
    }

    for (code, msg, sp, notes) in diags {
        push_diag(prog, code, msg, sp, notes);
    }

    if needs_embed_dir_type {
        let already_defined = prog.items.iter().any(|it| {
            matches!(
                it,
                Item::Record(r) if r.name == "EmbedDir"
            ) || matches!(
                it,
                Item::TypeAlias(ta) if ta.name == "EmbedDir"
            )
        });
        if already_defined {
            push_diag(
                prog,
                "E0872",
                "type name `EmbedDir` is reserved when using directory `@embed(...)`",
                Span::default(),
                Vec::new(),
            );
        } else {
            let mut synth = synthesize_embed_dir_items(&embed_dirs);
            synth.append(&mut prog.items);
            prog.items = synth;
        }
    }

    embedded_manifest.sort();
    embedded_manifest.dedup();
    prog.embedded_assets = embedded_manifest;
}
