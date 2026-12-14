fn main() {
    if std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        return;
    }

    // 1. Unified C11 Runtime Core (Perceus RC + Portable Core + Systems Core + OS + Net/Reactor + Sync/M:N + SIMD)
    //    Single source of truth living in `crates/taut-rt-src/c/`, shared with LLVM AOT, Wasm32,
    //    and Bare-Metal Freestanding.
    let rt_core_gen_h = "../taut-rt-src/c/taut_rt_core_gen.h";
    let perceus_core = "../taut-rt-src/c/taut_perceus_core.c";
    let portable_core = "../taut-rt-src/c/taut_portable_core.c";
    let systems_core = "../taut-rt-src/c/taut_systems_core.c";
    let os_core = "../taut-rt-src/c/taut_os.c";
    let net_core = "../taut-rt-src/c/taut_net.c";
    let sync_core = "../taut-rt-src/c/taut_sync.c";
    let simd_core = "../taut-rt-src/c/taut_simd_rt.c";
    let http_core = "../taut-rt-src/c/taut_http.c";
    let cov_core = "../taut-rt-src/c/taut_cov.c";
    for src in [
        rt_core_gen_h,
        perceus_core,
        portable_core,
        systems_core,
        os_core,
        net_core,
        sync_core,
        simd_core,
        http_core,
        cov_core,
    ] {
        println!("cargo:rerun-if-changed={src}");
    }
    let mut core_build = cc::Build::new();
    core_build
        .file(perceus_core)
        .define("TAUT_JIT_RUNTIME", None)
        .define("TAUT_THREAD_SAFE", None)
        .define("TAUT_INCLUDE_PORTABLE_CORE", None)
        .define("TAUT_INCLUDE_SYSTEMS_CORE", None)
        .define("TAUT_INCLUDE_OS", None)
        .define("TAUT_INCLUDE_NET", None)
        .define("TAUT_INCLUDE_SYNC", None)
        .define("TAUT_INCLUDE_SIMD", None)
        .define("TAUT_INCLUDE_HTTP", None)
        .define("TAUT_INCLUDE_COV", None);
    if std::env::var("CARGO_CFG_TARGET_ENV").as_deref() != Ok("msvc") {
        core_build.flag_if_supported("-std=c11");
    }
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("windows") {
        println!("cargo:rustc-link-lib=ws2_32");
        println!("cargo:rustc-link-lib=bcrypt");
    } else if std::env::var("CARGO_CFG_TARGET_FAMILY").as_deref() == Ok("unix") {
        let is_apple = std::env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple");
        let target = std::env::var("TARGET").unwrap_or_default();
        let host = std::env::var("HOST").unwrap_or_default();
        let has_libcurl = if is_apple || target == host {
            true
        } else {
            // Probe target C compiler for `<curl/curl.h>` on Linux cross-compilation targets
            // (e.g. i686-unknown-linux-gnu / armv7-unknown-linux-gnueabihf without foreign libcurl-dev).
            let probe_path = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap())
                .join("taut_curl_probe.c");
            let _ = std::fs::write(&probe_path, "#include <curl/curl.h>\nint taut_curl_ok(void){return 0;}\n");
            let compiler = cc::Build::new().get_compiler();
            compiler
                .to_command()
                .arg("-E")
                .arg(&probe_path)
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .map(|s| s.success())
                .unwrap_or(false)
        };
        if has_libcurl {
            println!("cargo:rustc-link-lib=curl");
        } else {
            core_build.define("TAUT_HTTP_NO_LIBCURL", None);
        }
    }
    core_build.compile("taut_perceus_core");

    // 2. Portable GPU linear+ReLU native runtime.
    let source = "../../packages/taut-gpu/native/linear_relu.m";
    println!("cargo:rerun-if-changed={source}");
    let cuda = "../../packages/taut-gpu/native/linear_cuda.c";
    println!("cargo:rerun-if-changed={cuda}");
    let mut build = cc::Build::new();
    build.file(cuda);
    if std::env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple") {
        build.flag("-fobjc-arc");
        for framework in ["Metal", "Foundation"] {
            println!("cargo:rustc-link-lib=framework={framework}");
        }
    } else {
        // Build the portable branch as C even when the host compiler has no Objective-C frontend.
        let out =
            std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("linear_relu.c");
        std::fs::copy(source, &out).expect("copy portable graph runtime");
        build.file(out).compile("taut_linear_relu");
        return;
    }
    build.file(source).compile("taut_linear_relu");
}
