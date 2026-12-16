use super::*;
use crate::driver::{find_kova_binary, map_target_to_kova, unique_temp_path};
use crate::driver_bridge::KOVA_TAUT_RT_BRIDGE_EXT_C;
use crate::ffi_bridge::try_compile_file_ex_in_process;
use crate::kbc::encode_kir_text_to_kbc;
use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn kir_bridge_strictly_on_demand_and_transitive_resolution() {
    let mut decls: BTreeMap<String, String> = BTreeMap::new();
    decls.insert(
        "kova_taut_println_i64".into(),
        "extern fn @kova_taut_println_i64(i64) -> () cc(c)".into(),
    );
    let mut out = String::new();
    emit_needed_kir_bridge_helpers(&mut decls, &mut out);
    assert!(out.is_empty(), "unused bridge helpers must emit ZERO KIR");
    assert!(decls.contains_key("kova_taut_println_i64"));

    // Transitive dependency: `rc_inc_and_share_list_if_rec_shared` -> `mark_list_records_shared`
    decls.insert(
        "kova_taut_rc_inc_and_share_list_if_rec_shared".into(),
        "extern fn @kova_taut_rc_inc_and_share_list_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)"
            .into(),
    );
    emit_needed_kir_bridge_helpers(&mut decls, &mut out);
    assert!(out.contains("fn @kova_taut_rc_inc_and_share_list_if_rec_shared("));
    assert!(out.contains("fn @kova_taut_mark_list_records_shared("));
    assert!(!decls.contains_key("kova_taut_rc_inc_and_share_list_if_rec_shared"));
    assert!(!decls.contains_key("kova_taut_mark_list_records_shared"));
    assert!(decls.contains_key("taut_rc_inc"));
}

#[test]
fn kir_bridge_zero_overlap_with_c_and_all_helpers_compile_in_kova() {
    // 1. Assert ZERO duplicate symbol definitions between `KOVA_TAUT_RT_BRIDGE_EXT_C` and `kir_bridge`.
    for &name in ALL_KIR_BRIDGE_HELPERS {
        let def_needle = format!("{}(", name);
        assert!(
            !KOVA_TAUT_RT_BRIDGE_EXT_C.contains(&def_needle),
            "symbol `{}` is defined in BOTH C bridge and pure-KIR bridge!",
            name
        );
    }

    // 2. Materialize ALL migrated pure-KIR helpers into one module and verify KBC + Kova native compile!
    let mut decls: BTreeMap<String, String> = BTreeMap::new();
    for &name in ALL_KIR_BRIDGE_HELPERS {
        decls.insert(name.to_string(), format!("extern fn @{}() -> () cc(c)", name));
    }
    let mut body = String::new();
    emit_needed_kir_bridge_helpers(&mut decls, &mut body);
    // DEF-75: kir_bridge must NEVER emit unprefixed libc symbol declarations (`free`, `malloc`,
    // `calloc`, etc.) that could collide with user `extern "C" fn` signatures!
    for libc_sym in [
        "free", "malloc", "calloc", "realloc", "memcpy", "memmove", "memset", "memcmp",
        "strlen", "abort", "exit", "puts", "printf",
    ] {
        assert!(
            !decls.contains_key(libc_sym),
            "DEF-75: kir_bridge emitted unprefixed libc extern `@{}` (must use `kova_taut_*`/`taut_*` prefix)!",
            libc_sym
        );
    }
    for &name in ALL_KIR_BRIDGE_HELPERS {
        assert!(
            !decls.contains_key(name),
            "migrated helper `{}` remained in extern_decls!",
            name
        );
        assert!(
            body.contains(&format!("fn @{}(", name)),
            "migrated helper `{}` was not emitted into KIR!",
            name
        );
    }

    let mut kir = String::from("module \"all_kir_bridge\"\n");
    for d in decls.values() {
        kir.push_str(d);
        kir.push('\n');
    }
    kir.push_str(&body);

    let kbc = encode_kir_text_to_kbc(&kir).expect("all pure-KIR bridge helpers must encode to KBC");
    if let Ok(kova_bin) = find_kova_binary() {
        let wire = unique_temp_path("all_kir_bridge", "kbc");
        let obj = unique_temp_path("all_kir_bridge", "o");
        fs::write(&wire, &kbc).expect("write kbc");
        let target = map_target_to_kova(None, Path::new("all_kir_bridge")).expect("target");
        let res = match try_compile_file_ex_in_process(
            Some(&kova_bin),
            &wire,
            target.kova_name,
            "O2",
            false,
            None,
            &obj,
        ) {
            Some(r) => r.map(|_| ()),
            None => {
                let out = Command::new(&kova_bin)
                    .args(["compile", wire.to_str().unwrap(), target.kova_name, obj.to_str().unwrap(), "-O2"])
                    .output()
                    .expect("run kova");
                if out.status.success() {
                    Ok(())
                } else {
                    Err(format!(
                        "{}\n{}",
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    ))
                }
            }
        };
        let _ = fs::remove_file(&wire);
        let _ = fs::remove_file(&obj);
        res.expect("Kova must verify and compile ALL 130+ pure-KIR bridge helpers cleanly!");
    }
}
