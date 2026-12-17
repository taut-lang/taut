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
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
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
        is_warning: false,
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

fn is_symlink_loop_io_err(e: &std::io::Error) -> bool {
    // POSIX ELOOP: macOS/BSD = 62, Linux = 40; Windows ERROR_CANT_RESOLVE_FILENAME = 1921.
    if matches!(e.raw_os_error(), Some(62 | 40 | 1921)) {
        return true;
    }
    e.to_string()
        .to_ascii_lowercase()
        .contains("too many levels of symbolic links")
}

/// Shared TOCTOU-safe bounded file reader enforcing BOTH `MAX_EMBED_FILE_BYTES` and
/// `MAX_EMBED_TOTAL_BYTES` against the actual bytes read (never trusting stale `stat` sizes).
fn read_bounded_embed_file(
    path: &Path,
    raw_display: &str,
    total_bytes: &mut u64,
) -> Result<Vec<u8>, (&'static str, String)> {
    let remaining = MAX_EMBED_TOTAL_BYTES.saturating_sub(*total_bytes);
    let cap = MAX_EMBED_FILE_BYTES.min(remaining);
    let file = fs::File::open(path).map_err(|e| {
        (
            "E0871",
            format!("`@embed(\"{}\")` failed to open file: {}", raw_display, e),
        )
    })?;
    let mut bytes = Vec::new();
    file.take(cap.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| {
            (
                "E0871",
                format!("`@embed(\"{}\")` failed to read file: {}", raw_display, e),
            )
        })?;
    let actual_len = bytes.len() as u64;
    if actual_len > MAX_EMBED_FILE_BYTES {
        return Err((
            "E0871",
            format!(
                "`@embed(\"{}\")` size (>= {} bytes) exceeds per-file cap of {} bytes",
                raw_display, actual_len, MAX_EMBED_FILE_BYTES
            ),
        ));
    }
    let new_total = total_bytes.saturating_add(actual_len);
    if new_total > MAX_EMBED_TOTAL_BYTES {
        return Err((
            "E0871",
            format!(
                "`@embed(\"{}\")` exceeds total embedded budget of {} bytes",
                raw_display, MAX_EMBED_TOTAL_BYTES
            ),
        ));
    }
    *total_bytes = new_total;
    Ok(bytes)
}

fn verify_within_sandbox(
    path: &Path,
    sandbox_root_canon: &Path,
    raw_display: &str,
) -> Result<(PathBuf, fs::Metadata), (&'static str, String)> {
    // Walk intermediate path components stepwise first so intermediate symlink escapes or
    // symlink cycles (`ELOOP`) are always diagnosed as `E0870` security violations (not `E0871`).
    if let Ok(rel) = path.strip_prefix(sandbox_root_canon) {
        let mut cur = sandbox_root_canon.to_path_buf();
        for comp in rel.components() {
            cur.push(comp);
            match fs::symlink_metadata(&cur) {
                Ok(sm) => {
                    if sm.file_type().is_symlink() {
                        let resolved = fs::canonicalize(&cur).map_err(|e| {
                            (
                                "E0870",
                                format!(
                                    "`@embed` security violation: symlink `{}` in `{}` failed to resolve (cycle or dangling target): {}",
                                    cur.display(),
                                    raw_display,
                                    e
                                ),
                            )
                        })?;
                        if !resolved.starts_with(sandbox_root_canon) {
                            return Err((
                                "E0870",
                                format!(
                                    "`@embed` security violation: symlink in `{}` escapes package sandbox `{}` -> `{}`",
                                    raw_display,
                                    sandbox_root_canon.display(),
                                    resolved.display()
                                ),
                            ));
                        }
                    }
                }
                Err(e) if is_symlink_loop_io_err(&e) => {
                    return Err((
                        "E0870",
                        format!(
                            "`@embed` security violation: symlink cycle encountered while resolving `{}`: {}",
                            raw_display, e
                        ),
                    ));
                }
                Err(e) => {
                    return Err((
                        "E0871",
                        format!("`@embed` asset `{}` not found or unreadable: {}", raw_display, e),
                    ));
                }
            }
        }
    } else if let Err(e) = fs::symlink_metadata(path) {
        let code = if is_symlink_loop_io_err(&e) { "E0870" } else { "E0871" };
        return Err((
            code,
            format!("`@embed` asset `{}` not found or unreadable: {}", raw_display, e),
        ));
    }
    let canon = fs::canonicalize(path).map_err(|e| {
        (
            "E0870",
            format!(
                "`@embed` security violation: failed to canonicalize `{}` (broken, cyclic, or escaping symlink): {}",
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
        let code = if is_symlink_loop_io_err(&e) { "E0870" } else { "E0871" };
        (
            code,
            format!("`@embed` asset `{}` metadata unreadable: {}", raw_display, e),
        )
    })?;
    Ok((canon, meta))
}

fn sha256_bytes(bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(bytes);
    h.finalize().into()
}

fn hex_of_32(digest: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(s, "{:02x}", b);
    }
    s
}

#[allow(clippy::too_many_arguments)]
fn walk_embed_dir_recursive(
    dir_canon: &Path,
    prefix_posix: &str,
    sandbox_root_canon: &Path,
    raw_root_display: &str,
    visited_dirs: &mut BTreeSet<PathBuf>,
    total_bytes: &mut u64,
    out: &mut Vec<(String, Vec<u8>, [u8; 32])>,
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
            let bytes = read_bounded_embed_file(&child_canon, &rel_posix, total_bytes)?;
            let sha = sha256_bytes(&bytes);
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
    let mut scan_attrs = |attrs: &[Attr], kind_str: &'static str| {
        for a in attrs {
            if attr_is_embed(a) {
                bad_spans.push((a.span, kind_str));
            }
        }
    };
    for item in &prog.items {
        match item {
            Item::Fn(f) => scan_attrs(&f.attrs, "fn"),
            Item::Record(r) => {
                scan_attrs(&r.attrs, "record");
                for fld in &r.fields {
                    scan_attrs(&fld.attrs, "record field");
                }
            }
            Item::Enum(e) => scan_attrs(&e.attrs, "enum"),
            Item::Interface(i) => {
                scan_attrs(&i.attrs, "trait");
                for m in &i.methods {
                    scan_attrs(&m.attrs, "trait method");
                }
            }
            Item::Impl(im) => {
                scan_attrs(&im.attrs, "impl");
                for m in &im.methods {
                    scan_attrs(&m.attrs, "impl method");
                }
            }
            Item::TypeAlias(t) => scan_attrs(&t.attrs, "type"),
            Item::ExternFn(ef) => scan_attrs(&ef.attrs, "extern fn"),
            Item::Bitfield(bf) => scan_attrs(&bf.attrs, "bitfield"),
            Item::Union(u) => {
                scan_attrs(&u.attrs, "union");
                for fld in &u.fields {
                    scan_attrs(&fld.attrs, "union field");
                }
            }
            Item::Macro(m) => scan_attrs(&m.attrs, "macro"),
            Item::AttrDecl(ad) => scan_attrs(&ad.attrs, "attr"),
            _ => {}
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

/// Computes a deterministic, declaration-order-independent 62-bit positive `EmbedDir` handle ID
/// using length-prefixed framing + fixed-width 32-byte SHA-256 manifest digest (zero delimiter ambiguity).
fn stable_embed_dir_id(
    const_name: &str,
    rel_posix: &str,
    dir_sha_bytes: &[u8; 32],
    used_ids: &BTreeSet<i64>,
) -> i64 {
    let mut salt: u64 = 0;
    loop {
        let mut h = Sha256::new();
        h.update(b"taut_embed_dir_id_v2:");
        h.update((const_name.len() as u64).to_le_bytes());
        h.update(const_name.as_bytes());
        h.update((rel_posix.len() as u64).to_le_bytes());
        h.update(rel_posix.as_bytes());
        h.update(dir_sha_bytes);
        h.update(salt.to_le_bytes());
        let digest = h.finalize();
        let raw = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        // Mask to positive non-zero 62-bit i64 (avoid 0 and -1 sentinel).
        let id = ((raw & 0x3FFF_FFFF_FFFF_FFFF) as i64).max(1);
        if !used_ids.contains(&id) {
            return id;
        }
        salt = salt.wrapping_add(1);
    }
}

fn collect_all_program_symbols(prog: &Program) -> BTreeSet<String> {
    let mut existing: BTreeSet<String> = BTreeSet::new();
    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                existing.insert(f.name.clone());
            }
            Item::ExternFn(ef) => {
                existing.insert(ef.name.clone());
            }
            Item::Const(c) => {
                existing.insert(c.name.clone());
            }
            Item::Record(r) => {
                existing.insert(r.name.clone());
            }
            Item::Enum(e) => {
                existing.insert(e.name.clone());
                for v in &e.variants {
                    existing.insert(v.name.clone());
                }
            }
            Item::Union(u) => {
                existing.insert(u.name.clone());
            }
            Item::Bitfield(b) => {
                existing.insert(b.name.clone());
            }
            Item::TypeAlias(ta) => {
                existing.insert(ta.name.clone());
            }
            Item::Interface(i) => {
                existing.insert(i.name.clone());
            }
            Item::Macro(m) => {
                existing.insert(m.name.clone());
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    existing.insert(m.name.clone());
                }
            }
            _ => {}
        }
    }
    existing
}

fn pick_hygienic_span_eq_name(prog: &Program) -> String {
    let existing = collect_all_program_symbols(prog);
    let base = "__taut_embed_span_eq_v1";
    if !existing.contains(base) {
        return base.to_string();
    }
    let mut n = 0usize;
    loop {
        let cand = format!("{}_{}", base, n);
        if !existing.contains(cand.as_str()) {
            return cand;
        }
        n += 1;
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

fn synthesize_embed_dir_items(dirs: &[EmbeddedDirSpec], span_eq_name: &str) -> Vec<Item> {
    let sp = Span::default(); // file_id = 0 -> universally visible across all packages!
    let mut items = Vec::new();

    // 1. Zero-byte runtime nominal handle (`D-54`): `@distinct @derive(Eq) pub type EmbedDir = Int`
    //    Pass 4.4 erases `EmbedDir` completely to a raw machine `i64` register (0 heap, 0 stack).
    if let Ok(parsed) = parse_with_file_id(
        "@derive(Eq)\npub type EmbedDir = Int\n",
        0,
    ) {
        items.extend(parsed.items);
    }

    // 2. Hygienic private `@mem.no_heap @verify.checkfree pure fn <span_eq_name>(a Span[UInt8], b Span[UInt8]) Bool`
    let helper_src = format!(
        r#"@inline
@mem.no_heap
@verify.checkfree
pure fn {}(a Span[UInt8], b Span[UInt8]) Bool {{
    if len(a) != len(b) {{
        return false
    }}
    var i = 0
    while i < len(a)
        invariant 0 <= i && i <= len(a) && len(a) == len(b)
        decreases len(a) - i
    {{
        if a[i] != b[i] {{
            return false
        }}
        i = i + 1
    }}
    true
}}
"#,
        span_eq_name
    );
    if let Ok(mut parsed) = parse_with_file_id(&helper_src, 0) {
        for item in &mut parsed.items {
            if let Item::Fn(f) = item {
                f.span = Span::default();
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
                    callee: Box::new(mk_ident(span_eq_name, sp)),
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
                    callee: Box::new(mk_ident(span_eq_name, sp)),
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
    let mut used_dir_ids: BTreeSet<i64> = BTreeSet::new();
    let mut embedded_dir_consts: BTreeMap<String, EmbeddedDirConstMeta> = BTreeMap::new();
    let mut needs_embed_dir_type = false;
    let mut embedded_manifest: Vec<(u32, String, String)> = Vec::new();
    let mut diags: Vec<(&'static str, String, Span, Vec<String>)> = Vec::new();

    // Count all top-level constant names upfront so duplicate/ambiguous `const` names can NEVER
    // receive trusted `embedded_dir_consts` provenance.
    let mut const_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &prog.items {
        if let Item::Const(c) = item {
            *const_name_counts.entry(c.name.clone()).or_insert(0) += 1;
        }
    }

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
            let bytes = match read_bounded_embed_file(&target_canon, &raw_path, &mut total_bytes) {
                Ok(b) => b,
                Err((code, msg)) => {
                    diags.push((code, msg, attr.span, Vec::new()));
                    set_fallback(c, false);
                    continue;
                }
            };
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
            let mut walked: Vec<(String, Vec<u8>, [u8; 32])> = Vec::new();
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

            // Unambiguous length-prefixed path + fixed 32-byte raw SHA-256 digest framing (zero delimiter ambiguity).
            let mut dir_hasher = Sha256::new();
            dir_hasher.update(b"taut_embed_dir_v2:");
            dir_hasher.update((walked.len() as u64).to_le_bytes());
            let mut entries = Vec::with_capacity(walked.len());
            for (ent_rel, bytes, sha_raw) in walked {
                dir_hasher.update((ent_rel.len() as u64).to_le_bytes());
                dir_hasher.update(ent_rel.as_bytes());
                dir_hasher.update(sha_raw);
                let sha_hex = hex_of_32(&sha_raw);
                embedded_manifest.push((
                    c.span.file_id,
                    format!("{}/{}", rel_posix, ent_rel),
                    sha_hex,
                ));
                entries.push(EmbeddedDirEntry {
                    rel_posix: ent_rel,
                    bytes,
                });
            }
            let dir_sha_raw: [u8; 32] = dir_hasher.finalize().into();
            let dir_sha_hex = hex_of_32(&dir_sha_raw);
            let dir_id = stable_embed_dir_id(&c.name, &rel_posix, &dir_sha_raw, &used_dir_ids);
            used_dir_ids.insert(dir_id);
            let count = entries.len() as i64;
            embedded_manifest.push((c.span.file_id, format!("{}/", rel_posix), dir_sha_hex));
            if const_name_counts.get(&c.name).copied().unwrap_or(0) > 1 {
                diags.push((
                    "E0872",
                    format!(
                        "duplicate constant name `{}` cannot carry `@embed` directory metadata",
                        c.name
                    ),
                    c.span,
                    Vec::new(),
                ));
                set_fallback(c, true);
                continue;
            }
            embedded_dir_consts.insert(
                c.name.clone(),
                EmbeddedDirConstMeta {
                    file_id: c.span.file_id,
                    span_start: c.span.start,
                    span_end: c.span.end,
                    dir_id,
                    entry_count: count,
                },
            );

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
        let already_defined = prog.items.iter().any(|it| match it {
            Item::Record(r) => r.name == "EmbedDir",
            Item::TypeAlias(ta) => ta.name == "EmbedDir",
            Item::Enum(e) => e.name == "EmbedDir",
            Item::Union(u) => u.name == "EmbedDir",
            Item::Bitfield(b) => b.name == "EmbedDir",
            Item::Interface(i) => i.name == "EmbedDir",
            _ => false,
        });
        if already_defined {
            push_diag(
                prog,
                "E0872",
                "type name `EmbedDir` is reserved when using directory `@embed(...)`",
                Span::default(),
                Vec::new(),
            );
            embedded_dir_consts.clear();
        } else {
            embed_dirs.sort_by_key(|d| d.id);
            let span_eq_name = pick_hygienic_span_eq_name(prog);
            let mut synth = synthesize_embed_dir_items(&embed_dirs, &span_eq_name);
            synth.append(&mut prog.items);
            prog.items = synth;
        }
    }

    embedded_manifest.sort();
    embedded_manifest.dedup();
    prog.embedded_assets = embedded_manifest;
    prog.embedded_dir_consts = embedded_dir_consts;
}

/// Post-macro-expansion hygiene gate for `@embed("dir/")` synthesized symbols (`R2-04`, `R2-01`).
/// Verifies that no macro expansion introduced:
/// 1. A duplicate `const` shadowing an `embedded_dir_consts` binding,
/// 2. A duplicate `EmbedDir` type definition colliding with compiler-synthesized `EmbedDir`, or
/// 3. A user/macro-generated function, const, or enum variant colliding with the generated
///    `__taut_embed_span_eq_v1*` helper (fail-closed `E0872`).
pub fn verify_post_expansion_embed_hygiene(prog: &mut Program) {
    if prog.embedded_dir_consts.is_empty() {
        return;
    }
    let mut const_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut embed_dir_type_count = 0usize;
    let mut synth_helper_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut other_syms: BTreeMap<String, Vec<Span>> = BTreeMap::new();

    for item in &prog.items {
        match item {
            Item::Const(c) => {
                *const_counts.entry(c.name.clone()).or_insert(0) += 1;
                other_syms.entry(c.name.clone()).or_default().push(c.span);
            }
            Item::Fn(f) => {
                if f.span == Span::default()
                    && f.name.starts_with("__taut_embed_span_eq_v1")
                {
                    *synth_helper_counts.entry(f.name.clone()).or_insert(0) += 1;
                } else {
                    other_syms.entry(f.name.clone()).or_default().push(f.span);
                }
            }
            Item::ExternFn(ef) => {
                other_syms.entry(ef.name.clone()).or_default().push(ef.span);
            }
            Item::Enum(e) => {
                if e.name == "EmbedDir" {
                    embed_dir_type_count += 1;
                }
                for v in &e.variants {
                    other_syms.entry(v.name.clone()).or_default().push(v.span);
                }
            }
            Item::Record(r) if r.name == "EmbedDir" => embed_dir_type_count += 1,
            Item::TypeAlias(ta) if ta.name == "EmbedDir" => embed_dir_type_count += 1,
            Item::Union(u) if u.name == "EmbedDir" => embed_dir_type_count += 1,
            Item::Bitfield(b) if b.name == "EmbedDir" => embed_dir_type_count += 1,
            Item::Interface(i) if i.name == "EmbedDir" => embed_dir_type_count += 1,
            _ => {}
        }
    }

    let mut dup_consts: Vec<String> = Vec::new();
    for cname in prog.embedded_dir_consts.keys() {
        if const_counts.get(cname).copied().unwrap_or(0) != 1 {
            dup_consts.push(cname.clone());
        }
    }
    for cname in dup_consts {
        prog.embedded_dir_consts.remove(&cname);
        push_diag(
            prog,
            "E0872",
            format!(
                "ambiguous post-expansion constant `{}` collides with `@embed` directory binding",
                cname
            ),
            Span::default(),
            Vec::new(),
        );
    }

    if embed_dir_type_count > 1 {
        prog.embedded_dir_consts.clear();
        push_diag(
            prog,
            "E0872",
            "post-expansion type definition `EmbedDir` collides with compiler-synthesized `EmbedDir`",
            Span::default(),
            Vec::new(),
        );
    }

    for (hname, count) in synth_helper_counts {
        if count > 1 || other_syms.contains_key(&hname) {
            let sp = other_syms
                .get(&hname)
                .and_then(|v| v.first().copied())
                .unwrap_or_default();
            prog.embedded_dir_consts.clear();
            push_diag(
                prog,
                "E0872",
                format!(
                    "macro-expanded symbol `{}` collides with internal `@embed` helper",
                    hname
                ),
                sp,
                Vec::new(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r4_p1_post_expansion_hygiene_catches_injected_helper_collision() {
        let dir = std::env::temp_dir().join(format!(
            "taut_embed_post_hyg_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("assets")).unwrap();
        fs::write(dir.join("assets/a.bin"), [1u8, 2]).unwrap();
        let src_path = dir.join("main.taut");
        let src = "@embed(\"assets/\")\nconst ASSETS EmbedDir\nfn main() Int { ASSETS.len() }\n";
        fs::write(&src_path, src).unwrap();

        let mut prog = parse_with_file_id(src, 0).expect("parse embed fixture");
        prog.source_files = vec![src_path.to_string_lossy().into_owned()];
        resolve_embedded_assets(&mut prog);
        assert!(
            prog.comptime_diagnostics.is_empty(),
            "clean embed should have 0 diags: {:?}",
            prog.comptime_diagnostics
        );
        assert!(
            prog.items.iter().any(|it| matches!(
                it,
                Item::Fn(f) if f.name == "__taut_embed_span_eq_v1" && f.span == Span::default()
            )),
            "synthesized helper must carry Span::default() identity"
        );

        // Simulate a post-expansion macro injecting a colliding `fn __taut_embed_span_eq_v1()`
        let injected = parse_with_file_id("fn __taut_embed_span_eq_v1() Int { 1 }\n", 1)
            .expect("parse injected colliding fn");
        prog.items.extend(injected.items);

        verify_post_expansion_embed_hygiene(&mut prog);
        assert!(
            prog.comptime_diagnostics.iter().any(|d| d.code == "E0872"),
            "R4 P1 #1: verify_post_expansion_embed_hygiene MUST emit E0872 on colliding helper, got: {:?}",
            prog.comptime_diagnostics
        );
        assert!(
            prog.embedded_dir_consts.is_empty(),
            "R4 P1 #1: trusted embedded_dir_consts must be cleared on helper collision"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
