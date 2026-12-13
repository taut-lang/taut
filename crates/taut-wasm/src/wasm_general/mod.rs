//! General-Purpose Taut -> Standalone Binary WebAssembly (`.wasm` 1.0 MVP) Compiler.
//! Zero external toolchain dependencies: directly compiles Taut `pub fn`s — including all scalar
//! widths (`Int8..Int64`, `UInt8..UInt64`, `Float16`, `BFloat16`, `Float32`, `Float64`, `Bool`),
//! refined types, `if/else`, `while`, `for` ranges & lists, `break`/`continue`, `defer`, `return`,
//! `match` (all 11 pattern forms + guards), `Record` / `RecordUpdate` / `mutate`, `Enum` / `Option` /
//! `Result` / `?`, `Tuple` / `LetTuple`, `List` / `Array` / `++` / `len` / `push`, `Text`,
//! `Bitfield`, `impl` methods, `as?` (`TryCast`), `inout` parameters, and direct/recursive calls —
//! into standalone LEB128 `.wasm` binaries runnable directly in V8/Node/browsers/Wasmtime.

mod emitter;
mod emitter_exprs;
mod mir_lower;
mod runtime;

#[cfg(test)]
mod tests;

pub use mir_lower::WasmMirLoweringStats;
use emitter::compile_wasm_fn;
use mir_lower::try_compile_wasm_fn_from_mir;
use runtime::{build_runtime_helpers, WasmRtIds};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use std::collections::BTreeMap;
use taut_syntax::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WasmTy {
    I64,
    F32,
    F64,
}

impl WasmTy {
    pub(super) fn byte(self) -> u8 {
        match self {
            WasmTy::I64 => 0x7E,
            WasmTy::F64 => 0x7C,
            WasmTy::F32 => 0x7D,
        }
    }
}

// Single-instruction scalar conversions in the MVP instruction set.
pub(super) fn conversion(from: WasmTy, to: WasmTy) -> Option<u8> {
    use WasmTy::*;
    match (from, to) {
        (F64, F32) => Some(0xB6),
        (F32, F64) => Some(0xBB),
        (I64, F32) => Some(0xB4),
        (I64, F64) => Some(0xB9),
        (F32, I64) => Some(0xAE),
        (F64, I64) => Some(0xB0),
        _ => None,
    }
}

pub(super) struct FnSigWasm {
    pub idx: u32,
    pub params: Vec<WasmTy>,
    pub param_is_inout: Vec<bool>,
    pub param_taut_tys: Vec<TypeExpr>,
    pub ret: Option<WasmTy>,
    pub ret_scalar: Option<ScalarKind>,
    pub ret_taut_ty: Option<TypeExpr>,
}

pub(super) struct WasmModuleMeta {
    pub aliases: BTreeMap<String, TypeExpr>,
    /// Record name -> ordered `(field_name, field_type)`
    pub records: BTreeMap<String, Vec<(String, TypeExpr)>>,
    /// `"Enum.Variant"` and unambiguous `"Variant"` -> tag id (`0, 1, ...`)
    pub enum_tags: BTreeMap<String, i64>,
    /// `"Enum.Variant"` and unambiguous `"Variant"` -> payload field types
    pub variant_payloads: BTreeMap<String, Vec<TypeExpr>>,
    /// `"Enum.Variant"` and unambiguous `"Variant"` -> enum name
    pub variant_enum: BTreeMap<String, String>,
    /// Interned string literals -> linear memory byte offset (`[len: i64, bytes...]`)
    pub string_offsets: BTreeMap<String, u32>,
}

/// Compiles all concrete non-async functions in `program` into a standalone `.wasm` 1.0 MVP binary.
pub fn compile_program_to_wasm(program: &Program) -> Result<Vec<u8>, String> {
    let (wasm, _stats) = compile_program_to_wasm_with_mir_stats(program)?;
    Ok(wasm)
}

/// Compiles `program` into a standalone `.wasm` 1.0 MVP binary, returning per-function
/// single-source `taut-mir` vs AST-fallback lowering statistics.
pub fn compile_program_to_wasm_with_mir_stats(
    program: &Program,
) -> Result<(Vec<u8>, WasmMirLoweringStats), String> {
    let rep = taut_verify::check_program(program);
    let gpu_analysis = rep.mir.gpu_analysis();
    let prepared = prepare_program_for_codegen_with_hir(
        program,
        Some(&rep.mir.infallible_casts),
        Some(&rep.mir.hir),
        |p| taut_gpu::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;

    let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut records: BTreeMap<String, Vec<(String, TypeExpr)>> = BTreeMap::new();
    let mut enum_tags: BTreeMap<String, i64> = BTreeMap::new();
    let mut variant_payloads: BTreeMap<String, Vec<TypeExpr>> = BTreeMap::new();
    let mut variant_enum: BTreeMap<String, String> = BTreeMap::new();

    // Built-in Option[T] and Result[T, E] tags & layouts
    let any_ty = TypeExpr::Named {
        name: "Int".into(),
        version: None,
        args: vec![],
        span: Span::default(),
    };
    for (k, tag, pay, en) in [
        ("None", 0i64, vec![], "Option"),
        ("Option.None", 0, vec![], "Option"),
        ("Some", 1, vec![any_ty.clone()], "Option"),
        ("Option.Some", 1, vec![any_ty.clone()], "Option"),
        ("Ok", 0, vec![any_ty.clone()], "Result"),
        ("Result.Ok", 0, vec![any_ty.clone()], "Result"),
        ("Err", 1, vec![any_ty.clone()], "Result"),
        ("Result.Err", 1, vec![any_ty.clone()], "Result"),
    ] {
        enum_tags.insert(k.into(), tag);
        variant_payloads.insert(k.into(), pay);
        variant_enum.insert(k.into(), en.into());
    }

    let mut variant_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &prepared.program.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.base.clone());
            }
            Item::Record(r) if r.type_params.is_empty() => {
                let fs: Vec<(String, TypeExpr)> = r
                    .fields
                    .iter()
                    .filter(|f| !f.is_ghost)
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect();
                records.insert(r.name.clone(), fs);
            }
            Item::Enum(e) if e.type_params.is_empty() => {
                for v in &e.variants {
                    *variant_name_counts.entry(v.name.clone()).or_default() += 1;
                }
            }
            _ => {}
        }
    }
    for item in &prepared.program.items {
        if let Item::Enum(e) = item {
            if !e.type_params.is_empty() {
                continue;
            }
            for (tag_idx, v) in e.variants.iter().enumerate() {
                let qual = format!("{}.{}", e.name, v.name);
                let pays: Vec<TypeExpr> = v.fields.iter().map(|f| f.ty.clone()).collect();
                enum_tags.insert(qual.clone(), tag_idx as i64);
                variant_payloads.insert(qual.clone(), pays.clone());
                variant_enum.insert(qual, e.name.clone());
                if variant_name_counts.get(&v.name).copied().unwrap_or(0) == 1
                    && !matches!(v.name.as_str(), "None" | "Some" | "Ok" | "Err")
                {
                    enum_tags.insert(v.name.clone(), tag_idx as i64);
                    variant_payloads.insert(v.name.clone(), pays);
                    variant_enum.insert(v.name.clone(), e.name.clone());
                }
            }
        }
    }

    let mut fns: Vec<&FnDecl> = Vec::new();
    for item in &prepared.program.items {
        if let Item::Fn(f) = item {
            if !f.is_ghost
                && !f.is_evolution_lens_fn()
                && !f.is_async
                && !f.is_test
                && f.type_params.is_empty()
            {
                fns.push(f);
            }
        }
    }
    if fns.is_empty() {
        return Err("no compilable functions found for wasm32 target".into());
    }

    // Intern all string literals into Section 11 Data Segment starting at offset 16 (8-byte aligned)
    let mut string_offsets: BTreeMap<String, u32> = BTreeMap::new();
    let mut data_bytes: Vec<u8> = Vec::new();
    let data_base: u32 = 16;
    intern_string("", data_base, &mut string_offsets, &mut data_bytes);
    intern_string("cast overflow", data_base, &mut string_offsets, &mut data_bytes);
    for f in &fns {
        collect_strings_block(&f.body, data_base, &mut string_offsets, &mut data_bytes);
    }
    let data_end = data_base + data_bytes.len() as u32;
    let heap_start = ((data_end.max(1024)) + 7) & !7;

    let meta = WasmModuleMeta {
        aliases,
        records,
        enum_tags,
        variant_payloads,
        variant_enum,
        string_offsets,
    };

    let mut sigs: BTreeMap<String, FnSigWasm> = BTreeMap::new();
    let mut ordered_sigs: Vec<(Vec<u8>, Option<u8>)> = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        let params: Vec<WasmTy> = f
            .params
            .iter()
            .map(|p| {
                if p.is_inout {
                    WasmTy::I64
                } else {
                    ty_to_wasm(&p.ty, &meta.aliases)
                }
            })
            .collect();
        let param_is_inout: Vec<bool> = f.params.iter().map(|p| p.is_inout).collect();
        let param_taut_tys: Vec<TypeExpr> = f.params.iter().map(|p| p.ty.clone()).collect();
        let ret = f.ret_ty.as_ref().map(|t| ty_to_wasm(t, &meta.aliases));
        let ret_scalar = f
            .ret_ty
            .as_ref()
            .and_then(|t| ty_to_scalar_kind(t, &meta.aliases));
        let ret_taut_ty = f.ret_ty.clone();
        sigs.insert(
            f.name.clone(),
            FnSigWasm {
                idx: idx as u32,
                params: params.clone(),
                param_is_inout,
                param_taut_tys,
                ret,
                ret_scalar,
                ret_taut_ty,
            },
        );
        ordered_sigs.push((
            params.iter().map(|t| t.byte()).collect(),
            ret.map(|t| t.byte()),
        ));
    }

    // Append pure-Wasm MVP runtime helper functions AFTER user functions
    let rt_base = fns.len() as u32;
    let (rt_ids, rt_sigs, rt_bodies): (WasmRtIds, Vec<(Vec<u8>, Option<u8>)>, Vec<Vec<u8>>) =
        build_runtime_helpers(rt_base);
    ordered_sigs.extend(rt_sigs);

    let total_funcs = ordered_sigs.len();

    let mut wasm = Vec::new();
    // Magic `\0asm` + Version 1
    wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);

    // Section 1: Type Section
    let mut type_sec = Vec::new();
    push_uleb(&mut type_sec, ordered_sigs.len() as u32);
    for (ps, rt) in &ordered_sigs {
        type_sec.push(0x60);
        push_uleb(&mut type_sec, ps.len() as u32);
        type_sec.extend_from_slice(ps);
        if let Some(r) = rt {
            type_sec.push(0x01);
            type_sec.push(*r);
        } else {
            type_sec.push(0x00);
        }
    }
    emit_section(&mut wasm, 1, &type_sec);

    // Section 3: Function Section
    let mut func_sec = Vec::new();
    push_uleb(&mut func_sec, total_funcs as u32);
    for i in 0..total_funcs {
        push_uleb(&mut func_sec, i as u32);
    }
    emit_section(&mut wasm, 3, &func_sec);

    // Section 5: Memory Section (32 initial pages = 2 MiB, auto-grown by __taut_alloc)
    let mut mem_sec = Vec::new();
    push_uleb(&mut mem_sec, 1);
    mem_sec.push(0x00);
    push_uleb(&mut mem_sec, 32);
    emit_section(&mut wasm, 5, &mem_sec);

    // Section 6: Global Section (Global 0 = mutable i32 $heap_ptr)
    let mut glob_sec = Vec::new();
    push_uleb(&mut glob_sec, 1);
    glob_sec.push(0x7F); // i32
    glob_sec.push(0x01); // mut
    glob_sec.push(0x41); // i32.const
    push_sleb32(&mut glob_sec, heap_start as i32);
    glob_sec.push(0x0B); // end
    emit_section(&mut wasm, 6, &glob_sec);

    // Section 7: Export Section (memory + all `pub fn`s + `main`)
    let mut exports: Vec<(String, u8, u32)> = vec![("memory".into(), 0x02, 0)];
    for (idx, f) in fns.iter().enumerate() {
        if f.is_pub || f.name == "main" {
            exports.push((f.name.clone(), 0x00, idx as u32));
        }
    }
    let mut exp_sec = Vec::new();
    push_uleb(&mut exp_sec, exports.len() as u32);
    for (name, kind, idx) in &exports {
        push_uleb(&mut exp_sec, name.len() as u32);
        exp_sec.extend_from_slice(name.as_bytes());
        exp_sec.push(*kind);
        push_uleb(&mut exp_sec, *idx);
    }
    emit_section(&mut wasm, 7, &exp_sec);

    // Lower prepared program once to single-source `taut-mir` SSA/CFG with verified proof hints!
    let mir_hints = rep.mir.to_mir_hints();
    let ssa_mir = taut_mir::lower_program_to_ssa_mir(&prepared.program, &mir_hints);
    let mir_fn_map: BTreeMap<&str, &taut_mir::MirFunction> = ssa_mir
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let mut mir_stats = WasmMirLoweringStats::default();

    // Section 10: Code Section
    let mut code_sec = Vec::new();
    push_uleb(&mut code_sec, total_funcs as u32);
    for f in &fns {
        let mir_body = if let Some(mfn) = mir_fn_map.get(f.name.as_str()) {
            try_compile_wasm_fn_from_mir(f, mfn, &sigs, &meta, &rt_ids)?
        } else {
            None
        };
        let body = match mir_body {
            Some(bytes) => {
                mir_stats.lowered_from_mir.push(f.name.clone());
                bytes
            }
            None => {
                mir_stats.fallback_to_ast.push(f.name.clone());
                compile_wasm_fn(
                    f,
                    &sigs,
                    &meta,
                    &rt_ids,
                    Some(&rep.mir.proved_no_overflow),
                    Some(&rep.mir.hir.text_cmp_nodes),
                )?
            }
        };
        push_uleb(&mut code_sec, body.len() as u32);
        code_sec.extend_from_slice(&body);
    }
    for rt_body in &rt_bodies {
        push_uleb(&mut code_sec, rt_body.len() as u32);
        code_sec.extend_from_slice(rt_body);
    }
    emit_section(&mut wasm, 10, &code_sec);

    // Section 11: Data Section (interned Text string literals)
    if !data_bytes.is_empty() {
        let mut data_sec = Vec::new();
        push_uleb(&mut data_sec, 1); // 1 active segment
        data_sec.push(0x00); // memory 0
        data_sec.push(0x41); // i32.const data_base
        push_sleb32(&mut data_sec, data_base as i32);
        data_sec.push(0x0B); // end
        push_uleb(&mut data_sec, data_bytes.len() as u32);
        data_sec.extend_from_slice(&data_bytes);
        emit_section(&mut wasm, 11, &data_sec);
    }

    Ok((wasm, mir_stats))
}

fn intern_string(
    s: &str,
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    buf: &mut Vec<u8>,
) {
    if offsets.contains_key(s) {
        return;
    }
    while buf.len() % 8 != 0 {
        buf.push(0);
    }
    let off = data_base + buf.len() as u32;
    offsets.insert(s.to_string(), off);
    let bytes = s.as_bytes();
    buf.extend_from_slice(&(bytes.len() as i64).to_le_bytes());
    buf.extend_from_slice(bytes);
    while buf.len() % 8 != 0 {
        buf.push(0);
    }
}

pub(super) fn cstr_intern_key(bytes: &[u8]) -> String {
    let mut k = String::with_capacity(9 + bytes.len() * 2);
    k.push_str("\0__cstr__");
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut k, "{:02x}", b);
    }
    k
}

fn intern_cstr_bytes(
    bytes: &[u8],
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    buf: &mut Vec<u8>,
) {
    let key = cstr_intern_key(bytes);
    if offsets.contains_key(&key) {
        return;
    }
    let off = data_base + buf.len() as u32;
    offsets.insert(key, off);
    buf.extend_from_slice(bytes);
    while buf.len() % 8 != 0 {
        buf.push(0);
    }
}

fn collect_strings_pat(
    pat: &Pattern,
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    buf: &mut Vec<u8>,
) {
    match pat {
        Pattern::Str(s, _) => intern_string(s, data_base, offsets, buf),
        Pattern::Bind { pat: inner, .. } => collect_strings_pat(inner, data_base, offsets, buf),
        Pattern::Tuple(ps, _) | Pattern::VariantMulti { patterns: ps, .. } => {
            for p in ps {
                collect_strings_pat(p, data_base, offsets, buf);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_strings_pat(p, data_base, offsets, buf);
            }
        }
        _ => {}
    }
}

fn collect_strings_expr(
    e: &Expr,
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    buf: &mut Vec<u8>,
) {
    match &e.kind {
        ExprKind::Str(s) => intern_string(s, data_base, offsets, buf),
        ExprKind::CStr(bytes) => intern_cstr_bytes(bytes, data_base, offsets, buf),
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::TryCast { expr, .. }
        | ExprKind::Try(expr)
        | ExprKind::Field { target: expr, .. }
        | ExprKind::TupleIndex { target: expr, .. } => {
            collect_strings_expr(expr, data_base, offsets, buf);
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_strings_expr(left, data_base, offsets, buf);
            collect_strings_expr(right, data_base, offsets, buf);
        }
        ExprKind::Call { callee, args } => {
            collect_strings_expr(callee, data_base, offsets, buf);
            for a in args {
                collect_strings_expr(&a.value, data_base, offsets, buf);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_strings_expr(cond, data_base, offsets, buf);
            collect_strings_block(then_block, data_base, offsets, buf);
            if let Some(eb) = else_branch {
                collect_strings_expr(eb, data_base, offsets, buf);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_strings_expr(scrutinee, data_base, offsets, buf);
            for arm in arms {
                for p in &arm.patterns {
                    collect_strings_pat(p, data_base, offsets, buf);
                }
                if let Some(g) = &arm.guard {
                    collect_strings_expr(g, data_base, offsets, buf);
                }
                collect_strings_expr(&arm.body, data_base, offsets, buf);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            collect_strings_block(b, data_base, offsets, buf);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for x in es {
                collect_strings_expr(x, data_base, offsets, buf);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => collect_strings_expr(value, data_base, offsets, buf),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_strings_expr(v, data_base, offsets, buf);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_strings_expr(base, data_base, offsets, buf);
            for (_, v) in fields {
                collect_strings_expr(v, data_base, offsets, buf);
            }
        }
        _ => {}
    }
}

fn collect_strings_block(
    blk: &Block,
    data_base: u32,
    offsets: &mut BTreeMap<String, u32>,
    buf: &mut Vec<u8>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } | Stmt::Expr { expr: value, .. } => {
                collect_strings_expr(value, data_base, offsets, buf);
            }
            Stmt::Assign { target, value, .. } => {
                collect_strings_expr(target, data_base, offsets, buf);
                collect_strings_expr(value, data_base, offsets, buf);
            }
            Stmt::Return { value: Some(v), .. } => collect_strings_expr(v, data_base, offsets, buf),
            Stmt::Assert { cond, .. } => collect_strings_expr(cond, data_base, offsets, buf),
            Stmt::While { cond, body, .. } => {
                collect_strings_expr(cond, data_base, offsets, buf);
                collect_strings_block(body, data_base, offsets, buf);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_strings_expr(iter, data_base, offsets, buf);
                if let Some(st) = step {
                    collect_strings_expr(st, data_base, offsets, buf);
                }
                collect_strings_block(body, data_base, offsets, buf);
            }
            Stmt::Defer { body, .. } | Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                collect_strings_block(body, data_base, offsets, buf);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_strings_expr(t, data_base, offsets, buf);
    }
}

pub(super) fn resolve_alias_base<'a>(
    ty: &'a TypeExpr,
    aliases: &'a BTreeMap<String, TypeExpr>,
) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(next) = aliases.get(name) {
                    cur = next;
                    continue;
                }
            }
        }
        break;
    }
    cur
}

pub(super) fn ty_to_scalar_kind(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
) -> Option<ScalarKind> {
    match resolve_alias_base(ty, aliases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => ScalarKind::from_name(name),
        _ => None,
    }
}

pub(super) fn ty_to_wasm(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> WasmTy {
    match resolve_alias_base(ty, aliases) {
        TypeExpr::Named { name, .. }
            if matches!(name.as_str(), "Float32" | "Float16" | "BFloat16") =>
        {
            WasmTy::F32
        }
        TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float" | "Float64") => {
            WasmTy::F64
        }
        _ => WasmTy::I64,
    }
}

pub(super) fn emit_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

pub(super) fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

pub(super) fn push_sleb32(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
}

pub(super) fn push_sleb64(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
}
