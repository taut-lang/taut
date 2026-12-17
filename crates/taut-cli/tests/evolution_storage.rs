use std::{fs, path::Path, process::Command};

use taut_syntax::{Item, parse};

#[test]
fn sqlite_retains_note_and_v1_edit_through_online_rollback() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let source = include_str!("../../../examples/evolution/order_v2.taut");
    let v2 = parse(source).unwrap();

    let dir = std::env::temp_dir().join(format!(
        "taut-order-storage-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&dir).unwrap();

    // 1. Run `taut evolve check --emit-migration` end-to-end through Pure-Taut `packages/taut-evolve`.
    let ddl_path = dir.join("migration.sql");
    let evolve_out = Command::new(env!("CARGO_BIN_EXE_taut"))
        .current_dir(&root)
        .args([
            "evolve",
            "check",
            "examples/evolution/order_v1.taut",
            "examples/evolution/order_v2.taut",
            "--emit-migration",
            ddl_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        evolve_out.status.success(),
        "taut evolve check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&evolve_out.stdout),
        String::from_utf8_lossy(&evolve_out.stderr)
    );
    let ddl = fs::read_to_string(&ddl_path).expect("read emitted migration DDL");

    let find_fn = |name: &str| {
        v2.items
            .iter()
            .find_map(|item| match item {
                Item::Fn(f) if f.name == name => Some(f),
                _ => None,
            })
            .unwrap()
    };

    // 2. Compile and Z3-verify the exact same lens bodies (`totality`, `roundtrip`, `reup`)
    // via `taut_verify::check_program`, then execute the online rollback scenario against SQLite.
    let body = |f: &taut_syntax::FnDecl| {
        let span = f.body.span;
        source[span.start..span.end]
            .replace("Order@v1", "OldOrder")
            .replace("Order@v2", "NewOrder")
    };
    let functions = format!(
        r#"
@derive(Eq)
record OldOrder {{ amount Int64 where self >= 0 }}
@derive(Eq)
record NewOrder {{ amount Int64 where self > 0
    note Option[Text] = None }}
@derive(Eq)
record LegacyZero {{ original_amount Int64 where self == 0 }}
pure fn up(old OldOrder) (NewOrder, Option[LegacyZero]) {}
pure fn down(new NewOrder, arch Option[LegacyZero]) OldOrder {}
pure fn reup(current OldOrder, retained_note Option[Text], prev_arch Option[LegacyZero]) (NewOrder, Option[LegacyZero]) {}
"#,
        body(find_fn("upgrade_order")),
        body(find_fn("downgrade_order")),
        body(find_fn("reupgrade_order"))
    );
    let plain_prog = parse(&functions).unwrap();
    let rec1 = plain_prog
        .items
        .iter()
        .find_map(|it| match it {
            Item::Record(r) if r.name == "OldOrder" => Some(r.clone()),
            _ => None,
        })
        .unwrap();
    let rec2 = plain_prog
        .items
        .iter()
        .find_map(|it| match it {
            Item::Record(r) if r.name == "NewOrder" => Some(r.clone()),
            _ => None,
        })
        .unwrap();
    let find_plain_fn = |name: &str| {
        plain_prog
            .items
            .iter()
            .find_map(|it| match it {
                Item::Fn(f) if f.name == name => Some(f.clone()),
                _ => None,
            })
            .unwrap()
    };
    let theorems = taut_verify::evolve_lens::synthesize_lens_law_theorems(
        &rec1,
        &rec2,
        &find_plain_fn("up"),
        &find_plain_fn("down"),
        Some(&find_plain_fn("reup")),
        &["note".to_string()],
    )
    .expect("synthesize lens law theorems");
    let mut verify_prog = plain_prog.clone();
    for th in theorems {
        verify_prog.items.push(Item::Fn(th));
    }
    taut_syntax::assign_node_ids(&mut verify_prog);
    let rep = taut_verify::check_program(&verify_prog);
    assert!(
        rep.ok,
        "lens totality/roundtrip/reup verification failed: {:?}",
        rep.diagnostics
    );

    let path = serde_json::to_string(&dir.join("orders.sqlite")).unwrap();
    let program = format!(
        "import taut_db.sqlite\nimport std.text\nimport std.os.io\n{functions}\n{}\npub fn main() Int {{ match exercise({path}, {}) {{ Ok(n) => n Err(e) => {{ io.println(e); -1 }} }} }}",
        include_str!("fixtures/order_storage.taut"),
        serde_json::to_string(&ddl).unwrap()
    );
    let file = dir.join("storage.taut");
    fs::write(&file, program).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_taut"))
        .current_dir(&root)
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&dir);
    let log = format!(
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        result.status.success() && log.contains("main() => 1\n") && log.contains("live_objects=0"),
        "{log}"
    );
}
