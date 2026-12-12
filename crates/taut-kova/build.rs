use std::env;
use std::path::PathBuf;

fn main() {
    println!("cargo::rustc-check-cfg=cfg(has_static_libkova)");
    println!("cargo::rustc-check-cfg=cfg(has_static_libkova_abi710)");
    println!("cargo:rerun-if-env-changed=KOVA_STATIC_LIB_DIR");
    println!("cargo:rerun-if-env-changed=TAUT_NO_STATIC_KOVA");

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
            println!("cargo:rustc-cfg=has_static_libkova");
            if let Ok(bytes) = std::fs::read(&cand) {
                let has_mem = bytes
                    .windows(b"kova_compile_kbc_mem".len())
                    .any(|w| w == b"kova_compile_kbc_mem");
                let has_free = bytes
                    .windows(b"kova_free_buf".len())
                    .any(|w| w == b"kova_free_buf");
                if has_mem && has_free {
                    println!("cargo:rustc-cfg=has_static_libkova_abi710");
                }
            }
            println!("cargo:rustc-link-search=native={}", dir.display());
            println!("cargo:rustc-link-lib=static=kova");
            return;
        }
    }
}
