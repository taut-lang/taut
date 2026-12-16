// Compile-time & unit-tested C99 `kova.h` FFI signature verifier (`DEF-15` countermeasure)
// and static `libkova.a` runtime-pollution detector (`DEF-11` / duplicate-symbol guard).
//
// This file is shared cleanly between `crates/taut-kova/build.rs` (via `include!`) and
// `crates/taut-kova/src/lib.rs` so the exact same parser and checks run both at compile time
// and in `cargo test -p taut-kova --lib`.

/// Strip C `//` line comments and `/* ... */` block comments from a C99 header.
fn strip_c_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedCDecl {
    ret_type: String,
    name: String,
    params: Vec<String>,
}

/// Extract `extern ... <name>(<params>);` C function prototypes from a C99 header.
fn parse_extern_c_decls(header_src: &str) -> Vec<ParsedCDecl> {
    let cleaned = strip_c_comments(header_src);
    let mut decls = Vec::new();
    for raw_stmt in cleaned.split(';') {
        let mut stmt = raw_stmt.trim();
        // Drop leading preprocessor lines (`#pragma`, `#include`, `#ifdef`, `#endif`, etc.)
        // and `extern "C" {` wrapper openers that precede a declaration in the same `;` slice.
        loop {
            let trimmed = stmt.trim_start();
            if trimmed.starts_with('#') {
                if let Some(nl) = trimmed.find('\n') {
                    stmt = &trimmed[nl + 1..];
                    continue;
                }
                stmt = "";
                break;
            }
            if let Some(brace) = trimmed.find('{') {
                let prefix = trimmed[..brace].trim();
                if prefix.starts_with("extern \"C\"") || prefix.is_empty() {
                    stmt = &trimmed[brace + 1..];
                    continue;
                }
            }
            if let Some(rest) = trimmed.strip_prefix('}') {
                stmt = rest;
                continue;
            }
            stmt = trimmed;
            break;
        }
        let stmt = stmt.trim();
        if !stmt.starts_with("extern ") && !stmt.starts_with("extern\t") && !stmt.starts_with("extern\n")
        {
            continue;
        }
        let Some(open_paren) = stmt.find('(') else {
            continue;
        };
        let Some(close_paren) = stmt.rfind(')') else {
            continue;
        };
        if close_paren <= open_paren {
            continue;
        }
        let before_paren = stmt[..open_paren].trim();
        let Some(name_start) = before_paren
            .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .map(|idx| idx + 1)
        else {
            continue;
        };
        let name = before_paren[name_start..].trim();
        if name.is_empty() {
            continue;
        }
        let ret_type = before_paren[..name_start]
            .trim()
            .strip_prefix("extern")
            .unwrap_or(before_paren[..name_start].trim())
            .trim()
            .to_string();
        let params_raw = stmt[open_paren + 1..close_paren].trim();
        let params: Vec<String> = if params_raw.is_empty() || params_raw == "void" {
            Vec::new()
        } else {
            params_raw
                .split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect()
        };
        decls.push(ParsedCDecl {
            ret_type,
            name: name.to_string(),
            params,
        });
    }
    decls
}

fn check_decl_signature(
    decl: &ParsedCDecl,
    expected_param_is_ptr: &[bool],
    expect_non_void_ret: bool,
) -> Result<(), String> {
    if expect_non_void_ret && decl.ret_type.trim() == "void" {
        return Err(format!(
            "`{}` return type mismatch in kova.h: expected non-void integer return, got `void`",
            decl.name
        ));
    }
    if !expect_non_void_ret && decl.ret_type.trim() != "void" {
        return Err(format!(
            "`{}` return type mismatch in kova.h: expected `void`, got `{}`",
            decl.name, decl.ret_type
        ));
    }
    if decl.params.len() != expected_param_is_ptr.len() {
        return Err(format!(
            "`{}` arity mismatch in kova.h: ffi_bridge.rs expects {} parameter(s), but kova.h declares {} (`{}`)",
            decl.name,
            expected_param_is_ptr.len(),
            decl.params.len(),
            decl.params.join(", ")
        ));
    }
    for (idx, (param, &want_ptr)) in decl
        .params
        .iter()
        .zip(expected_param_is_ptr.iter())
        .enumerate()
    {
        let has_ptr = param.contains('*');
        if has_ptr != want_ptr {
            return Err(format!(
                "`{}` parameter #{} mismatch in kova.h (`{}`): ffi_bridge.rs expects a {} parameter",
                decl.name,
                idx,
                param,
                if want_ptr { "pointer (`*`)" } else { "scalar integer (non-pointer)" }
            ));
        }
    }
    Ok(())
}

/// Verify that `kova.h` declarations match the exact C-ABI signatures assumed by `ffi_bridge.rs`.
///
/// Specifically guards against `DEF-15`:
/// - `kova_compile_kbc_mem` MUST have 6 parameters:
///   `(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot) -> int64_t`
/// - `kova_free_buf` MUST have 2 parameters: `(const uint8_t* ptr, int64_t len) -> void`
/// - `kova_abi_version`, `kova_compile_file`, `kova_compile_file_ex` match their base ABIs.
///
/// When `require_abi710` is `true`, `kova_compile_kbc_mem` and `kova_free_buf` are required to be
/// declared; when `false`, they are validated whenever present in the header.
pub fn verify_kova_header_signatures(header_src: &str, require_abi710: bool) -> Result<(), String> {
    let decls = parse_extern_c_decls(header_src);
    let find = |sym: &str| decls.iter().find(|d| d.name == sym);

    if let Some(d) = find("kova_abi_version") {
        check_decl_signature(d, &[], true)?;
    }
    if let Some(d) = find("kova_compile_file") {
        // (const uint8_t* in_path, int64_t target_id, int64_t opt_level, const uint8_t* out_path) -> int64_t
        check_decl_signature(d, &[true, false, false, true], true)?;
    }
    if let Some(d) = find("kova_compile_file_ex") {
        // (const uint8_t* in_path, int64_t target_id, int64_t opt_level, int64_t debug_flag, const uint8_t* cache_dir, const uint8_t* out_path) -> int64_t
        check_decl_signature(d, &[true, false, false, false, true, true], true)?;
    }
    if let Some(d) = find("kova_free_buf") {
        // (const uint8_t* ptr, int64_t len) -> void
        check_decl_signature(d, &[true, false], false)?;
    } else if require_abi710 {
        return Err("kova.h is missing ABI 710 declaration `kova_free_buf`".into());
    }
    if let Some(d) = find("kova_compile_kbc_mem") {
        // (const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot) -> int64_t
        check_decl_signature(d, &[true, false, true, false, true, true], true)?;
    } else if require_abi710 {
        return Err("kova.h is missing ABI 710 declaration `kova_compile_kbc_mem`".into());
    }
    if let Some(d) = find("kova_compile_kbc_mem_reentrant") {
        // (const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level,
        //  int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t* out_err_ptr_slot, int64_t* out_err_len_slot) -> int64_t
        check_decl_signature(d, &[true, false, true, false, true, true, true, true], true)?;
    }
    Ok(())
}

fn is_taut_runtime_obj_member(member_name: &str) -> bool {
    let base = member_name
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(member_name)
        .trim();
    let lower = base.to_ascii_lowercase();
    if !(lower.ends_with(".o") || lower.ends_with(".obj")) {
        return false;
    }
    lower.starts_with("taut_rtpure_")
        || lower.starts_with("taut_rt_")
        || lower.starts_with("rtpure_")
        || lower.starts_with("rtcore_")
        || lower.starts_with("rt_f")
        || lower.starts_with("kova_rt_")
        || lower.starts_with("kova_taut_perceus_bridge_")
        || lower.starts_with("kova_taut_http_bridge_")
        || lower == "taut_perceus_core.o"
        || lower == "taut_perceus_core.obj"
}

/// Returns `true` if a static archive (`libkova.a` / `kova.lib`) bundles Taut runtime objects
/// (`taut_rtpure_*.o`, `taut_rt_*.o`, `taut_perceus_core.o`) — i.e., was built without
/// `--lib static --no-runtime`.
///
/// Linking a runtime-polluted `libkova.a` into `taut` alongside `taut-rt` causes hundreds of
/// duplicate-symbol linker warnings and can hijack `taut_assert_fail` during JIT testing.
pub fn archive_bundles_taut_runtime(bytes: &[u8]) -> bool {
    const MAGIC: &[u8] = b"!<arch>\n";
    if bytes.len() < MAGIC.len() || &bytes[..MAGIC.len()] != MAGIC {
        return false;
    }
    let mut pos = MAGIC.len();
    let mut gnu_long_names: Option<&[u8]> = None;

    while pos + 60 <= bytes.len() {
        let hdr = &bytes[pos..pos + 60];
        if &hdr[58..60] != b"`\n" {
            break;
        }
        let raw_name = std::str::from_utf8(&hdr[0..16]).unwrap_or("").trim();
        let size_str = std::str::from_utf8(&hdr[48..58]).unwrap_or("").trim();
        let Ok(size) = size_str.parse::<usize>() else {
            break;
        };
        pos += 60;
        if pos + size > bytes.len() {
            break;
        }
        let member_data = &bytes[pos..pos + size];

        if raw_name == "//" {
            gnu_long_names = Some(member_data);
        } else if let Some(ext_len_str) = raw_name.strip_prefix("#1/") {
            if let Ok(ext_len) = ext_len_str.trim().parse::<usize>() {
                if ext_len <= member_data.len() {
                    let name_bytes = &member_data[..ext_len];
                    let trimmed = name_bytes
                        .iter()
                        .position(|&b| b == 0)
                        .map(|z| &name_bytes[..z])
                        .unwrap_or(name_bytes);
                    if let Ok(name) = std::str::from_utf8(trimmed) {
                        if is_taut_runtime_obj_member(name) {
                            return true;
                        }
                    }
                }
            }
        } else if let Some(off_str) = raw_name.strip_prefix('/') {
            if let (Ok(off), Some(table)) = (off_str.trim().parse::<usize>(), gnu_long_names) {
                if off < table.len() {
                    let slice = &table[off..];
                    let end = slice
                        .iter()
                        .position(|&b| b == b'\n' || b == 0)
                        .unwrap_or(slice.len());
                    if let Ok(name) = std::str::from_utf8(&slice[..end]) {
                        let name = name.trim_end_matches('/');
                        if is_taut_runtime_obj_member(name) {
                            return true;
                        }
                    }
                }
            }
        } else {
            let name = raw_name.trim_end_matches('/');
            if is_taut_runtime_obj_member(name) {
                return true;
            }
        }

        pos += size;
        if pos % 2 == 1 {
            pos += 1;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    const ABI710_HEADER: &str = r#"
/* Auto-generated C99 FFI header by Taut compiler */
#pragma once
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
extern int64_t kova_abi_version(void);
extern int64_t kova_compile_file(const uint8_t* in_path, int64_t target_id, int64_t opt_level, const uint8_t* out_path);
extern int64_t kova_compile_file_ex(const uint8_t* in_path, int64_t target_id, int64_t opt_level, int64_t debug_flag, const uint8_t* cache_dir, const uint8_t* out_path);
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot);
#ifdef __cplusplus
}
#endif
"#;

    const ABI700_HEADER: &str = r#"
extern int64_t kova_abi_version(void);
extern int64_t kova_compile_file(const uint8_t* in_path, int64_t target_id, int64_t opt_level, const uint8_t* out_path);
extern int64_t kova_compile_file_ex(const uint8_t* in_path, int64_t target_id, int64_t opt_level, int64_t debug_flag, const uint8_t* cache_dir, const uint8_t* out_path);
"#;

    fn build_synthetic_ar(members: &[(&str, &[u8])]) -> Vec<u8> {
        let mut out = Vec::from(&b"!<arch>\n"[..]);
        for &(name, body) in members {
            let (hdr_name, payload): (String, Vec<u8>) = if name.len() > 15 {
                let mut p = name.as_bytes().to_vec();
                while p.len() % 4 != 0 {
                    p.push(0);
                }
                let ext_len = p.len();
                p.extend_from_slice(body);
                (format!("#1/{}", ext_len), p)
            } else {
                (format!("{}/", name), body.to_vec())
            };
            let hdr = format!(
                "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                hdr_name,
                "0",
                "0",
                "0",
                "100644",
                payload.len()
            );
            assert_eq!(hdr.len(), 60);
            out.extend_from_slice(hdr.as_bytes());
            out.extend_from_slice(&payload);
            if payload.len() % 2 == 1 {
                out.push(b'\n');
            }
        }
        out
    }

    #[test]
    fn accepts_valid_abi710_and_abi700_headers() {
        verify_kova_header_signatures(ABI710_HEADER, true).expect("ABI 710 header valid");
        verify_kova_header_signatures(ABI700_HEADER, false).expect("ABI 700 header valid");
        let missing = verify_kova_header_signatures(ABI700_HEADER, true)
            .expect_err("require_abi710 must reject header without kova_compile_kbc_mem");
        assert!(missing.contains("kova_free_buf") || missing.contains("kova_compile_kbc_mem"));
    }

    #[test]
    fn rejects_def15_five_arg_kova_compile_kbc_mem() {
        let bad = r#"
extern int64_t kova_abi_version(void);
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem(const uint8_t* kbc_ptr, int64_t kbc_len, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot);
"#;
        let err = verify_kova_header_signatures(bad, false)
            .expect_err("must reject 5-arg DEF-15 kova_compile_kbc_mem signature");
        assert!(err.contains("kova_compile_kbc_mem") && err.contains("6"), "err: {err}");
    }

    #[test]
    fn rejects_def15_non_pointer_target_arg_in_kova_compile_kbc_mem() {
        let bad = r#"
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem(const uint8_t* kbc_ptr, int64_t kbc_len, int64_t target_id, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot);
"#;
        let err = verify_kova_header_signatures(bad, false)
            .expect_err("must reject scalar target_id instead of target_cstr pointer");
        assert!(
            err.contains("kova_compile_kbc_mem") && err.contains("parameter #2"),
            "err: {err}"
        );
    }

    #[test]
    fn accepts_reentrant_abi_header_and_rejects_malformed_reentrant_signature() {
        let reentrant_hdr = format!(
            "{}\nextern int64_t kova_compile_kbc_mem_reentrant(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t* out_err_ptr_slot, int64_t* out_err_len_slot);\n",
            ABI710_HEADER
        );
        verify_kova_header_signatures(&reentrant_hdr, true)
            .expect("reentrant ABI 710 header must validate cleanly");

        let bad_arity = r#"
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem_reentrant(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot);
"#;
        let err = verify_kova_header_signatures(bad_arity, false)
            .expect_err("6-arg kova_compile_kbc_mem_reentrant must be rejected");
        assert!(
            err.contains("kova_compile_kbc_mem_reentrant") && err.contains("8"),
            "unexpected err: {err}"
        );

        let bad_err_slot = r#"
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem_reentrant(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t out_err_ptr_slot, int64_t* out_err_len_slot);
"#;
        let err2 = verify_kova_header_signatures(bad_err_slot, false)
            .expect_err("scalar out_err_ptr_slot must be rejected");
        assert!(
            err2.contains("kova_compile_kbc_mem_reentrant") && err2.contains("parameter #6"),
            "unexpected err2: {err2}"
        );
    }

    #[test]
    fn detects_taut_runtime_objects_inside_static_archive() {
        let clean = build_synthetic_ar(&[("taut_ll_1234_1.o", b"OBJ1"), ("kova_extra.o", b"OBJ2")]);
        assert!(
            !archive_bundles_taut_runtime(&clean),
            "clean --no-runtime archive must not be flagged"
        );

        let polluted_bsd = build_synthetic_ar(&[
            ("taut_ll_90586_1.o", b"OBJ1"),
            ("taut_rtpure_core_a_90586_1.o", b"RT"),
        ]);
        assert!(
            archive_bundles_taut_runtime(&polluted_bsd),
            "BSD extended-name archive bundling taut_rtpure_*.o must be flagged"
        );

        let polluted_short = build_synthetic_ar(&[("taut_rt_1.o", b"RT")]);
        assert!(
            archive_bundles_taut_runtime(&polluted_short),
            "short-name archive bundling taut_rt_*.o must be flagged"
        );
        for rt_obj in [
            "rtpure_core_a_7e9f59a7__8f10f1f1fd1bc2a3c7eaa6c2.o",
            "rt_ff3c_7e9f59a7__1c86b89ba13f3a567411b8cd.o",
            "kova_rt_core_abi_aarch64_12345678.o",
        ] {
            let polluted_cgu = build_synthetic_ar(&[("unit_main.o", b"OBJ"), (rt_obj, b"RT")]);
            assert!(
                archive_bundles_taut_runtime(&polluted_cgu),
                "DEF-124: archive bundling cached runtime object `{}` must be flagged",
                rt_obj
            );
        }
    }
}
