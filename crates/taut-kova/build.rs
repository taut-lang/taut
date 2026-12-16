use std::env;
use std::path::{Path, PathBuf};

#[allow(dead_code)]
mod kova_header_check {
    include!("src/kova_header_check.rs");
}

fn validate_header_at(path: &Path, require_abi710: bool) {
    if !path.is_file() {
        return;
    }
    println!("cargo:rerun-if-changed={}", path.display());
    let src = std::fs::read_to_string(path).unwrap_or_else(|e| {
        panic!("taut-kova build.rs: failed to read `{}`: {}", path.display(), e)
    });
    if let Err(err) = kova_header_check::verify_kova_header_signatures(&src, require_abi710) {
        panic!(
            "taut-kova FFI signature mismatch against `{}`: {}",
            path.display(),
            err
        );
    }
}

fn main() {
    println!("cargo::rustc-check-cfg=cfg(has_static_libkova)");
    println!("cargo::rustc-check-cfg=cfg(has_static_libkova_abi710)");
    println!("cargo::rustc-check-cfg=cfg(has_static_libkova_reentrant)");
    println!("cargo:rerun-if-env-changed=KOVA_STATIC_LIB_DIR");
    println!("cargo:rerun-if-env-changed=KOVA_INCLUDE_DIR");
    println!("cargo:rerun-if-env-changed=TAUT_NO_STATIC_KOVA");

    // Always verify any explicit `KOVA_INCLUDE_DIR/kova.h` or workspace-sibling `kova/include/kova.h`
    // so C-ABI drift (`DEF-15`) fails loudly at compile time even when using `dlopen` / CLI mode.
    if let Ok(inc) = env::var("KOVA_INCLUDE_DIR") {
        let p = PathBuf::from(inc.trim());
        if !p.as_os_str().is_empty() {
            let hdr = if p.is_file() { p } else { p.join("kova.h") };
            validate_header_at(&hdr, false);
        }
    }
    if let Ok(manifest_dir) = env::var("CARGO_MANIFEST_DIR") {
        let sibling_hdr = PathBuf::from(&manifest_dir).join("../../../kova/include/kova.h");
        validate_header_at(&sibling_hdr, false);
    }

    if env::var("CARGO_FEATURE_KOVA_STATIC").is_err() {
        return;
    }
    if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        return;
    }
    if env::var("TAUT_NO_STATIC_KOVA").ok().as_deref() == Some("1") {
        return;
    }

    let is_msvc = env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("msvc");
    let lib_file = if is_msvc { "kova.lib" } else { "libkova.a" };

    let mut search_dirs: Vec<PathBuf> = Vec::new();
    if let Ok(explicit) = env::var("KOVA_STATIC_LIB_DIR") {
        let p = PathBuf::from(explicit.trim());
        if !p.as_os_str().is_empty() {
            search_dirs.push(p);
        }
    }
    if let Ok(manifest_dir) = env::var("CARGO_MANIFEST_DIR") {
        let m = PathBuf::from(manifest_dir);
        search_dirs.push(m.join("../../../kova/dist/lib"));
        search_dirs.push(m.join("../../vendor/libkova"));
    }
    if let Ok(home) = env::var("HOME") {
        search_dirs.push(PathBuf::from(home).join(".local/lib"));
    }
    if let Ok(profile) = env::var("USERPROFILE") {
        search_dirs.push(PathBuf::from(profile).join(".local").join("lib"));
    }

    for dir in search_dirs {
        let cand = dir.join(lib_file);
        if cand.is_file() {
            println!("cargo:rerun-if-changed={}", cand.display());
            // Validate sibling `kova.h` next to the discovered archive before linking.
            validate_header_at(&dir.join("../include/kova.h"), false);
            validate_header_at(&dir.join("kova.h"), false);

            let bytes = std::fs::read(&cand).ok();
            if let Some(ref raw) = bytes {
                if kova_header_check::archive_bundles_taut_runtime(raw) {
                    println!(
                        "cargo:warning=taut-kova: skipping static `{}` because it bundles Taut runtime objects (rebuild libkova with `--lib static --no-runtime` to avoid duplicate symbols); falling back to dlopen/CLI",
                        cand.display()
                    );
                    continue;
                }
            }

            println!("cargo:rustc-cfg=has_static_libkova");
            if let Some(raw) = bytes {
                let has_mem = raw
                    .windows(b"kova_compile_kbc_mem".len())
                    .any(|w| w == b"kova_compile_kbc_mem");
                let has_reentrant = raw
                    .windows(b"kova_compile_kbc_mem_reentrant".len())
                    .any(|w| w == b"kova_compile_kbc_mem_reentrant");
                let has_free = raw
                    .windows(b"kova_free_buf".len())
                    .any(|w| w == b"kova_free_buf");
                if has_mem && has_free {
                    println!("cargo:rustc-cfg=has_static_libkova_abi710");
                }
                if has_reentrant && has_free {
                    println!("cargo:rustc-cfg=has_static_libkova_reentrant");
                }
            }
            println!("cargo:rustc-link-search=native={}", dir.display());
            println!("cargo:rustc-link-lib=static=kova");
            return;
        }
    }
}
