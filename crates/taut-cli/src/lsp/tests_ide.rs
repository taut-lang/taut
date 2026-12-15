#[cfg(test)]
mod ide_ux_tests {
    use super::super::LspServer;
    use super::super::protocol::{read_lsp_message, write_lsp_message};
    use serde_json::{Value, json};
    use std::io::Cursor;

    fn frame(msg: &Value) -> Vec<u8> {
        let mut buf = Vec::new();
        write_lsp_message(&mut buf, msg).unwrap();
        buf
    }

    fn read_all_messages(bytes: &[u8]) -> Vec<Value> {
        let mut cur = Cursor::new(bytes);
        let mut out = Vec::new();
        while let Ok(Some(m)) = read_lsp_message(&mut cur) {
            out.push(m);
        }
        out
    }

    #[test]
    fn lsp_d26_multi_package_definition_hover_and_import_jump() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_lsp_d26_ux_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("pkg_a")).unwrap();
        std::fs::create_dir_all(tmp.join("pkg_b")).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"demo_d26\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let a_path = tmp.join("pkg_a").join("pkg_a.taut");
        let a_sib_path = tmp.join("pkg_a").join("z_extra.taut");
        let b_path = tmp.join("pkg_b").join("pkg_b.taut");
        let main_path = tmp.join("main.taut");

        let a_src = r#"pub record Point {
    px Int
    py Int
}

pub enum Op {
    Add
    Sub
}

pub pure fn compute(lhs Int, rhs Int) Int {
    lhs + rhs
}
"#;
        let a_sib_src = r#"pub pure fn sibling_double(v Int) Int {
    compute(v, v)
}
"#;
        let b_src = r#"pub pure fn compute(lhs Int, rhs Int) Int {
    lhs - rhs
}
"#;
        let main_src = r#"import pkg_a as pa
import pkg_b as pb
import pkg_a.{Point as Pt}

pub fn run_demo() Int {
    let p = Pt { px = 3, py = 4 }
    let op = pa.Op.Add
    let s = match op {
        Add => pa.compute(p.px, p.py)
        Sub => pb.compute(p.px, p.py)
    }
    let d = pb.compute(10, 2)
    s + d
}
"#;
        std::fs::write(&a_path, a_src).unwrap();
        std::fs::write(&a_sib_path, a_sib_src).unwrap();
        std::fs::write(&b_path, b_src).unwrap();
        std::fs::write(&main_path, main_src).unwrap();

        let main_canon = std::fs::canonicalize(&main_path).unwrap();
        let a_canon = std::fs::canonicalize(&a_path).unwrap();
        let a_sib_canon = std::fs::canonicalize(&a_sib_path).unwrap();
        let b_canon = std::fs::canonicalize(&b_path).unwrap();

        let main_uri = format!("file://{}", main_canon.display());
        let a_sib_uri = format!("file://{}", a_sib_canon.display());

        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "rootUri": format!("file://{}", tmp.display()) } })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": main_uri, "languageId": "taut", "version": 1, "text": main_src } }
        })));
        // id 2: definition on `pb.compute` (line 11: `    let d = pb.compute(10, 2)`) -> pkg_b/pkg_b.taut!
        let pb_line = main_src.lines().position(|l| l.contains("pb.compute(10, 2)")).unwrap();
        let pb_col = main_src.lines().nth(pb_line).unwrap().find("compute").unwrap() + 2;
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": pb_line, "character": pb_col } }
        })));
        // id 3: definition on `pa.compute` -> pkg_a/pkg_a.taut!
        let pa_line = main_src.lines().position(|l| l.contains("pa.compute(p.px")).unwrap();
        let pa_col = main_src.lines().nth(pa_line).unwrap().find("compute").unwrap() + 2;
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": pa_line, "character": pa_col } }
        })));
        // id 4: hover on `pb.compute`
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 4, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": pb_line, "character": pb_col } }
        })));
        // id 5: click on `import pkg_b as pb` -> pkg_b/pkg_b.taut
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 5, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": 1, "character": 9 } }
        })));
        // id 6: click on `Point` in `import pkg_a.{Point as Pt}` -> pkg_a/pkg_a.taut line 0
        let imp_pt_col = main_src.lines().nth(2).unwrap().find("Point").unwrap() + 1;
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 6, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": 2, "character": imp_pt_col } }
        })));
        // id 7: click on record literal field `px` in `Pt { px = 3, py = 4 }` -> FieldDecl `px` in pkg_a.taut line 1
        let pt_line = main_src.lines().position(|l| l.contains("Pt { px = 3")).unwrap();
        let px_col = main_src.lines().nth(pt_line).unwrap().find("px").unwrap();
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 7, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": pt_line, "character": px_col } }
        })));
        // id 8: click on `Add` in `pa.Op.Add` -> EnumVariant `Add` in pkg_a.taut line 6
        let op_line = main_src.lines().position(|l| l.contains("pa.Op.Add")).unwrap();
        let add_col = main_src.lines().nth(op_line).unwrap().find("Add").unwrap() + 1;
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 8, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": op_line, "character": add_col } }
        })));
        // id 9: click on namespace `pb` in `pb.compute` -> pkg_b/pkg_b.taut
        let pb_ns_col = main_src.lines().nth(pb_line).unwrap().find("pb.").unwrap();
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 9, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": pb_line, "character": pb_ns_col } }
        })));
        // id 10: open sibling file `pkg_a/z_extra.taut` (active_file_id != 0) and jump to `compute` in `pkg_a.taut` (file_id == 0 or 1)!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": a_sib_uri, "languageId": "taut", "version": 1, "text": a_sib_src } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 10, "method": "textDocument/definition",
            "params": { "textDocument": { "uri": a_sib_uri }, "position": { "line": 1, "character": 6 } }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut out = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut out));
        let msgs = read_all_messages(&out);

        let get_res = |id: u64| msgs.iter().find(|m| m.get("id") == Some(&json!(id))).unwrap()["result"].clone();

        let def_pb = get_res(2);
        assert!(
            def_pb["uri"].as_str().unwrap_or("").ends_with(&b_canon.to_string_lossy().to_string()),
            "expected pb.compute -> pkg_b.taut, got: {:?}",
            def_pb
        );
        let def_pa = get_res(3);
        assert!(
            def_pa["uri"].as_str().unwrap_or("").ends_with(&a_canon.to_string_lossy().to_string()),
            "expected pa.compute -> pkg_a.taut, got: {:?}",
            def_pa
        );
        let hover_pb = get_res(4);
        assert!(
            hover_pb["contents"]["value"].as_str().unwrap_or("").contains("fn "),
            "expected hover on pb.compute, got: {:?}",
            hover_pb
        );
        let def_imp_b = get_res(5);
        assert!(
            def_imp_b["uri"].as_str().unwrap_or("").ends_with(&b_canon.to_string_lossy().to_string()),
            "expected import pkg_b -> pkg_b.taut, got: {:?}",
            def_imp_b
        );
        let def_imp_pt = get_res(6);
        assert!(
            def_imp_pt["uri"].as_str().unwrap_or("").ends_with(&a_canon.to_string_lossy().to_string())
                && def_imp_pt["range"]["start"]["line"] == json!(0),
            "expected selective import Point -> pkg_a.taut:0, got: {:?}",
            def_imp_pt
        );
        let def_px = get_res(7);
        assert!(
            def_px["uri"].as_str().unwrap_or("").ends_with(&a_canon.to_string_lossy().to_string())
                && def_px["range"]["start"]["line"] == json!(1),
            "expected record literal field `px` -> pkg_a.taut:1, got: {:?}",
            def_px
        );
        let def_add = get_res(8);
        assert!(
            def_add["uri"].as_str().unwrap_or("").ends_with(&a_canon.to_string_lossy().to_string())
                && def_add["range"]["start"]["line"] == json!(6),
            "expected enum variant `pa.Op.Add` -> pkg_a.taut:6, got: {:?}",
            def_add
        );
        let def_ns = get_res(9);
        assert!(
            def_ns["uri"].as_str().unwrap_or("").ends_with(&b_canon.to_string_lossy().to_string()),
            "expected namespace `pb` -> pkg_b.taut, got: {:?}",
            def_ns
        );
        let def_sib = get_res(10);
        assert!(
            def_sib["uri"].as_str().unwrap_or("").ends_with(&a_canon.to_string_lossy().to_string())
                && def_sib["range"]["start"]["line"] == json!(10),
            "expected sibling file jump to `compute` in pkg_a.taut:10, got: {:?}",
            def_sib
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn lsp_inlay_hints_nested_blocks_params_range_and_utf16() {
        let src = r#"// 中文注释：测试 UTF-16 列偏移
pub pure fn combine(first Int, second Int) Int {
    first + second
}

pub fn demo(flag Bool) Int {
    let base = 10
    if flag {
        let inside_if = combine(1, 2)
        let first = 5
        let kept = combine(first, 99)
        inside_if + kept
    } else {
        let inside_else = base + 1
        inside_else
    }
}
"#;
        let uri = "file:///taut-virtual-lsp/inlay_ux.taut";
        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        })));
        // Full file hints
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/inlayHint",
            "params": { "textDocument": { "uri": uri } }
        })));
        // Viewport range filter: only lines 12..=15 (`else` branch)
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": { "start": { "line": 12, "character": 0 }, "end": { "line": 15, "character": 0 } }
            }
        })));
        // Disable parameter hints via workspace/didChangeConfiguration
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "taut": { "inlayHints": { "parameters": false, "proofBadges": false } } } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 4, "method": "textDocument/inlayHint",
            "params": { "textDocument": { "uri": uri } }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut out = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut out));
        let msgs = read_all_messages(&out);

        let all_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).unwrap()["result"].as_array().unwrap();
        // Nested `if` and `else` let type hints
        let if_line = src.lines().position(|l| l.contains("let inside_if")).unwrap() as u64;
        let else_line = src.lines().position(|l| l.contains("let inside_else")).unwrap() as u64;
        assert!(
            all_hints.iter().any(|h| h["position"]["line"] == json!(if_line) && h["label"] == json!(": Int")),
            "expected `: Int` type hint inside `if` branch (line {}), got: {:?}",
            if_line,
            all_hints
        );
        assert!(
            all_hints.iter().any(|h| h["position"]["line"] == json!(else_line) && h["label"] == json!(": Int")),
            "expected `: Int` type hint inside `else` branch (line {}), got: {:?}",
            else_line,
            all_hints
        );
        // Call-site parameter hints: `combine(1, 2)` gets `first:` and `second:`; `combine(first, 99)` skips `first:`!
        assert!(
            all_hints.iter().any(|h| h["position"]["line"] == json!(if_line) && h["label"] == json!("first:") && h["kind"] == json!(2)),
            "expected `first:` param hint on combine(1, 2), got: {:?}",
            all_hints
        );
        assert!(
            all_hints.iter().any(|h| h["position"]["line"] == json!(if_line) && h["label"] == json!("second:") && h["kind"] == json!(2)),
            "expected `second:` param hint on combine(1, 2), got: {:?}",
            all_hints
        );
        let kept_line = src.lines().position(|l| l.contains("let kept = combine")).unwrap() as u64;
        assert!(
            !all_hints.iter().any(|h| h["position"]["line"] == json!(kept_line) && h["label"] == json!("first:")),
            "should NOT emit redundant `first:` hint when arg is `first`, got: {:?}",
            all_hints
        );
        assert!(
            all_hints.iter().any(|h| h["position"]["line"] == json!(kept_line) && h["label"] == json!("second:")),
            "expected `second:` hint on literal `99`, got: {:?}",
            all_hints
        );

        // Viewport range filter respected
        let range_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).unwrap()["result"].as_array().unwrap();
        assert!(!range_hints.is_empty());
        assert!(
            range_hints.iter().all(|h| {
                let ln = h["position"]["line"].as_u64().unwrap();
                (12..=15).contains(&ln)
            }),
            "expected all hints inside viewport 12..=15, got: {:?}",
            range_hints
        );

        // Config toggle respected
        let no_param_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).unwrap()["result"].as_array().unwrap();
        assert!(
            !no_param_hints.iter().any(|h| h["kind"] == json!(2)),
            "expected 0 parameter/badge hints after disabling via configuration, got: {:?}",
            no_param_hints
        );
    }

    #[test]
    fn lsp_code_lens_run_test_all_and_list_tests() {
        let src = r#"pub fn main() Int {
    42
}

@test
fn test_alpha() {
    let x = 1 + 2
    assert x == 3
}

@test
fn test_beta() {
    assert 2 * 3 == 6
}
"#;
        let uri = "file:///taut-virtual-lsp/run_and_tests.taut";
        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/codeLens",
            "params": { "textDocument": { "uri": uri } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "taut/listTests",
            "params": { "textDocument": { "uri": uri } }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut out = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut out));
        let msgs = read_all_messages(&out);

        let lenses = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).unwrap()["result"].as_array().unwrap();
        assert!(
            lenses.iter().any(|l| l["command"]["command"] == json!("taut.runFile") && l["command"]["title"] == json!("▶ Run")),
            "expected `▶ Run` CodeLens on main(), got: {:?}",
            lenses
        );
        assert!(
            lenses.iter().any(|l| l["command"]["command"] == json!("taut.debugFile")),
            "expected `🐞 Debug` CodeLens on main(), got: {:?}",
            lenses
        );
        assert!(
            lenses.iter().any(|l| l["command"]["command"] == json!("taut.runAllTests") && l["command"]["title"].as_str().unwrap_or("").contains("2")),
            "expected `▶▶ Run All Tests (2)` CodeLens, got: {:?}",
            lenses
        );
        assert!(
            lenses.iter().any(|l| l["command"]["command"] == json!("taut.runTest") && l["command"]["arguments"][1] == json!("test_alpha")),
            "expected `▶ Run Test` CodeLens for test_alpha, got: {:?}",
            lenses
        );
        assert!(
            lenses.iter().any(|l| l["command"]["command"] == json!("taut.runTest") && l["command"]["arguments"][1] == json!("test_beta")),
            "expected `▶ Run Test` CodeLens for test_beta, got: {:?}",
            lenses
        );

        let listed = &msgs.iter().find(|m| m.get("id") == Some(&json!(3))).unwrap()["result"];
        let tests = listed["tests"].as_array().unwrap();
        assert_eq!(tests.len(), 2, "expected 2 tests from taut/listTests, got: {:?}", listed);
        assert_eq!(tests[0]["name"], json!("test_alpha"));
        assert_eq!(tests[1]["name"], json!("test_beta"));
    }

    #[test]
    fn lsp_wave2_type_def_declaration_prepare_rename_selection_range_links_and_utf16() {
        let tmp = std::env::temp_dir().join(format!("taut_lsp_wave2_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("util")).unwrap();
        let tmp = std::fs::canonicalize(&tmp).unwrap();
        std::fs::write(tmp.join("taut.toml"), "[package]\nname = \"wave2\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(
            tmp.join("util/types.taut"),
            "pub record Metric {\n    value Int\n}\n\npub enum Mode {\n    Fast\n    Exact\n}\n",
        )
        .unwrap();
        std::fs::write(tmp.join("helper.c"), "int taut_dummy_helper(void) { return 1; }\n").unwrap();

        let main_path = tmp.join("main.taut");
        let main_src = concat!(
            "import util as u\n",
            "import std.ffi\n",
            "\n",
            "@ffi.c_src(\"helper.c\")\n",
            "extern \"C\" fn taut_dummy_helper() Int32\n",
            "\n",
            "pub record Boxed {\n",
            "    metric u.Metric\n",
            "}\n",
            "\n",
            "impl Boxed {\n",
            "    pub pure fn read_val(self) Int {\n",
            "        self.metric.value\n",
            "    }\n",
            "}\n",
            "\n",
            "pub pure fn demo() Int {\n",
            "    let item = Boxed { metric = u.Metric { value = 7 } }\n",
            "    let msg = \"你好世界\"; let total = item.read_val()\n",
            "    total\n",
            "}\n",
        );
        std::fs::write(&main_path, main_src).unwrap();
        let main_uri = crate::lsp::protocol::path_to_uri(&main_path);
        let types_uri = crate::lsp::protocol::path_to_uri(&tmp.join("util/types.taut"));
        let c_uri = crate::lsp::protocol::path_to_uri(&tmp.join("helper.c"));

        let item_line = main_src.lines().position(|l| l.contains("let total = item.read_val()")).unwrap();
        let line_text = main_src.lines().nth(item_line).unwrap();
        // UTF-16 offset of `item` AFTER CJK string `"你好世界"` (each CJK char = 3 UTF-8 bytes, 1 UTF-16 code unit!)
        let item_byte = line_text.find("item").unwrap();
        let item_utf16 = line_text[..item_byte].encode_utf16().count();
        let total_byte = line_text.find("total").unwrap();
        let total_utf16 = line_text[..total_byte].encode_utf16().count();
        let let_byte = line_text.find("let").unwrap();
        let let_utf16 = line_text[..let_byte].encode_utf16().count();
        let u_line = main_src.lines().position(|l| l.contains("u.Metric {")).unwrap();
        let u_col = main_src.lines().nth(u_line).unwrap().find("u.Metric").unwrap();

        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": main_uri, "languageId": "taut", "version": 1, "text": main_src } }
        })));
        // 2. typeDefinition on `item` -> jumps to `record Boxed`
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/typeDefinition",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": item_line, "character": item_utf16 + 1 } }
        })));
        // 3. declaration on namespace alias `u` -> jumps to `import util as u` (line 0)
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/declaration",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": u_line, "character": u_col } }
        })));
        // 4. prepareRename on `total` (after CJK) -> returns exact UTF-16 range & placeholder `"total"`
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 4, "method": "textDocument/prepareRename",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": item_line, "character": total_utf16 + 2 } }
        })));
        // 5. prepareRename on keyword `let` -> must return null
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 5, "method": "textDocument/prepareRename",
            "params": { "textDocument": { "uri": main_uri }, "position": { "line": item_line, "character": let_utf16 + 1 } }
        })));
        // 6. selectionRange on `item` -> nested chain (word -> expr -> stmt -> block -> fn -> doc)
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 6, "method": "textDocument/selectionRange",
            "params": {
                "textDocument": { "uri": main_uri },
                "positions": [{ "line": item_line, "character": item_utf16 + 1 }]
            }
        })));
        // 7. documentLink -> links for `import util as u` and `@ffi.c_src("helper.c")`
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 7, "method": "textDocument/documentLink",
            "params": { "textDocument": { "uri": main_uri } }
        })));
        // 8. documentSymbol -> includes `impl Boxed` with child method `read_val`
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 8, "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": main_uri } }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut out = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut out));
        let msgs = read_all_messages(&out);

        // Verify initialize advertises all Wave 2 providers
        let caps = &msgs.iter().find(|m| m.get("id") == Some(&json!(1))).unwrap()["result"]["capabilities"];
        assert_eq!(caps["typeDefinitionProvider"], json!(true));
        assert_eq!(caps["declarationProvider"], json!(true));
        assert_eq!(caps["selectionRangeProvider"], json!(true));
        assert_eq!(caps["renameProvider"]["prepareProvider"], json!(true));
        assert!(caps["documentLinkProvider"].is_object());

        // 2. typeDefinition -> `record Boxed` (line 6)
        let td = &msgs.iter().find(|m| m.get("id") == Some(&json!(2))).unwrap()["result"];
        assert_eq!(td["uri"], json!(main_uri), "expected Boxed in main.taut, got: {:?}", td);
        assert_eq!(td["range"]["start"]["line"], json!(6), "expected record Boxed at line 6, got: {:?}", td);

        // 3. declaration -> `import util as u` (line 0)
        let decl = &msgs.iter().find(|m| m.get("id") == Some(&json!(3))).unwrap()["result"];
        assert_eq!(decl["uri"], json!(main_uri), "expected import decl in main.taut, got: {:?}", decl);
        assert_eq!(decl["range"]["start"]["line"], json!(0), "expected line 0 import decl, got: {:?}", decl);

        // 4. prepareRename -> exact UTF-16 range after CJK
        let pr = &msgs.iter().find(|m| m.get("id") == Some(&json!(4))).unwrap()["result"];
        assert_eq!(pr["placeholder"], json!("total"), "unexpected prepareRename: {:?}", pr);
        assert_eq!(pr["range"]["start"]["character"], json!(total_utf16 as u64));
        assert_eq!(pr["range"]["end"]["character"], json!((total_utf16 + 5) as u64));

        // 5. prepareRename on keyword -> null
        let pr_kw = &msgs.iter().find(|m| m.get("id") == Some(&json!(5))).unwrap()["result"];
        assert!(pr_kw.is_null(), "keyword must not be renameable, got: {:?}", pr_kw);

        // 6. selectionRange -> depth >= 4 nested parents
        let sr = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).unwrap()["result"].as_array().unwrap();
        assert_eq!(sr.len(), 1);
        let mut depth = 0usize;
        let mut cur = Some(&sr[0]);
        while let Some(node) = cur {
            depth += 1;
            cur = node.get("parent");
        }
        assert!(depth >= 4, "expected nested selectionRange depth >= 4, got {}: {:?}", depth, sr);

        // 7. documentLink -> both `util/types.taut` and `helper.c`
        let links = msgs.iter().find(|m| m.get("id") == Some(&json!(7))).unwrap()["result"].as_array().unwrap();
        assert!(
            links.iter().any(|l| l["target"] == json!(types_uri)),
            "expected import link to util/types.taut, got: {:?}",
            links
        );
        assert!(
            links.iter().any(|l| l["target"] == json!(c_uri)),
            "expected @ffi.c_src link to helper.c, got: {:?}",
            links
        );

        // 8. documentSymbol -> includes `impl Boxed` -> `read_val`
        let syms = msgs.iter().find(|m| m.get("id") == Some(&json!(8))).unwrap()["result"].as_array().unwrap();
        let impl_sym = syms.iter().find(|s| s["name"] == json!("impl Boxed")).expect("impl Boxed symbol");
        assert!(
            impl_sym["children"].as_array().unwrap().iter().any(|c| c["name"] == json!("read_val")),
            "expected child method read_val in impl Boxed, got: {:?}",
            impl_sym
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn lsp_residual_trap_inlay_hints_opt_in_and_hover() {
        let tmp = std::env::temp_dir().join(format!("taut_lsp_traps_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let tmp = std::fs::canonicalize(&tmp).unwrap();

        let src_path = tmp.join("traps.taut");
        let src = concat!(
            "fn safe_get(xs List[Int], i Int) Int\n",
            "    requires 0 <= i && i < xs.len()\n",
            "{\n",
            "    xs[i]\n",
            "}\n",
            "\n",
            "fn risky_get(xs List[Int], i Int, a Int, b Int) Int {\n",
            "    let v = xs[i]\n",
            "    let q = a / b\n",
            "    v + q\n",
            "}\n",
        );
        std::fs::write(&src_path, src).unwrap();
        let uri = crate::lsp::protocol::path_to_uri(&src_path);
        let idx_line = src.lines().position(|l| l.contains("let v = xs[i]")).unwrap();
        let idx_col = src.lines().nth(idx_line).unwrap().find("xs[i]").unwrap() + 2;

        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        })));
        // 2. Default inlayHint (residualTraps = false) -> no residual trap hint
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 12, "character": 0 } }
            }
        })));
        // 3. Hover on residual `xs[i]` -> mentions residual runtime trap
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri }, "position": { "line": idx_line, "character": idx_col } }
        })));
        // 4. Enable `taut.inlayHints.residualTraps = true` via didChangeConfiguration
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "taut": { "inlayHints": { "residualTraps": true } } } }
        })));
        // 5. InlayHint with residualTraps = true -> surfaces bounds-check and div-by-zero hints!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 5, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 12, "character": 0 } }
            }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut output = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut output));
        let msgs = read_all_messages(&output);

        let hints_default = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).unwrap()["result"]
            .as_array()
            .unwrap();
        assert!(
            hints_default.iter().all(|h| !h["label"].as_str().unwrap_or("").contains("bounds-check")),
            "residual trap inlay hints must be opt-in (off by default), got: {:?}",
            hints_default
        );

        let hover = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).unwrap()["result"].clone();
        let hover_val = hover["contents"]["value"].as_str().unwrap_or("");
        assert!(
            hover_val.contains("Residual Runtime Trap") && hover_val.contains("bounds-check"),
            "expected residual runtime trap details in hover on `xs[i]`, got: {:?}",
            hover
        );

        let hints_enabled = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).unwrap()["result"]
            .as_array()
            .unwrap();
        assert!(
            hints_enabled.iter().any(|h| h["label"].as_str().unwrap_or("").contains("bounds-check")),
            "expected bounds-check inlay hint when residualTraps=true, got: {:?}",
            hints_enabled
        );
        assert!(
            hints_enabled.iter().any(|h| h["label"].as_str().unwrap_or("").contains("div-by-zero")),
            "expected div-by-zero inlay hint when residualTraps=true, got: {:?}",
            hints_enabled
        );
        // Safe function `safe_get` (lines 0..=4) MUST have ZERO residual trap inlay hints!
        assert!(
            hints_enabled.iter().all(|h| {
                let lbl = h["label"].as_str().unwrap_or("");
                let ln = h["position"]["line"].as_u64().unwrap_or(999);
                !(lbl.contains("⚠") && ln <= 4)
            }),
            "safe_get must receive ZERO residual trap inlay hints, got: {:?}",
            hints_enabled
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn lsp_residual_trap_index_assign_hover_half_open_and_char_range() {
        let tmp = std::env::temp_dir().join(format!("taut_lsp_traps_r2_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let tmp = std::fs::canonicalize(&tmp).unwrap();

        let src_path = tmp.join("assign_traps.taut");
        let src = concat!(
            "fn write_risky(inout xs List[Int], i Int) {\n",
            "    xs[i] = 1\n",
            "}\n",
            "\n",
            "fn read_risky(xs List[Int], i Int) Int {\n",
            "    let v = xs[i] + 1\n",
            "    v\n",
            "}\n",
        );
        std::fs::write(&src_path, src).unwrap();
        let uri = crate::lsp::protocol::path_to_uri(&src_path);

        let assign_line = src.lines().position(|l| l.contains("xs[i] = 1")).unwrap();
        let assign_col = src.lines().nth(assign_line).unwrap().find("xs[i]").unwrap() + 2; // on `[`

        let read_line = src.lines().position(|l| l.contains("let v = xs[i] + 1")).unwrap();
        let read_xs_start = src.lines().nth(read_line).unwrap().find("xs[i]").unwrap();
        let read_after_end_col = read_xs_start + "xs[i]".len(); // space immediately after `xs[i]` (half-open boundary!)

        let mut input = Vec::new();
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
            "params": { "settings": { "taut": { "inlayHints": { "residualTraps": true } } } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        })));
        // 2. Hover on `xs[i] = 1` bracket -> must include BOTH indexed assignment AND residual bounds-check!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri }, "position": { "line": assign_line, "character": assign_col } }
        })));
        // 3. Hover at exact `span_end` (space immediately after `xs[i]`) -> must NOT report `xs[i]` bounds-check!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri }, "position": { "line": read_line, "character": read_after_end_col } }
        })));
        // 4. Character-bounded inlayHint range ending at EXACT hint position (`read_after_end_col`)
        //    must EXCLUDE the hint (half-open `[start, end)` exclusive endpoint!).
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 4, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": read_line, "character": 0 },
                    "end": { "line": read_line, "character": read_after_end_col }
                }
            }
        })));
        // 5. Empty range `[pos, pos]` at exact hint position must also EXCLUDE the hint!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 5, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": read_line, "character": read_after_end_col },
                    "end": { "line": read_line, "character": read_after_end_col }
                }
            }
        })));
        // 6. Range ending 1 character PAST hint position must INCLUDE the hint!
        input.extend(frame(&json!({
            "jsonrpc": "2.0", "id": 6, "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": read_line, "character": read_after_end_col },
                    "end": { "line": read_line, "character": read_after_end_col + 1 }
                }
            }
        })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null })));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit", "params": null })));

        let mut output = Vec::new();
        let mut srv = LspServer::new();
        assert!(srv.run_loop(&mut input.as_slice(), &mut output));
        let msgs = read_all_messages(&output);

        let assign_hover = msgs.iter().find(|m| m.get("id") == Some(&json!(2))).unwrap()["result"].clone();
        let assign_val = assign_hover["contents"]["value"].as_str().unwrap_or("");
        assert!(
            assign_val.contains("indexed assignment")
                && assign_val.contains("Residual Runtime Trap")
                && assign_val.contains("bounds-check"),
            "Part 3 #6b: indexed assignment hover MUST append residual bounds-check details, got: {:?}",
            assign_hover
        );

        let after_hover = msgs.iter().find(|m| m.get("id") == Some(&json!(3))).unwrap()["result"].clone();
        let after_val = after_hover["contents"]["value"].as_str().unwrap_or("");
        assert!(
            !after_val.contains("bounds-check"),
            "Part 3 #7: hover at exact half-open `span_end` immediately after `xs[i]` must NOT attach `xs[i]` bounds-check, got: {:?}",
            after_hover
        );

        let exact_end_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(4))).unwrap()["result"]
            .as_array()
            .unwrap();
        assert!(
            exact_end_hints
                .iter()
                .all(|h| !h["label"].as_str().unwrap_or("").contains("bounds-check")),
            "Part 3 P2: exclusive range ending at exact hint position must exclude bounds-check hint, got: {:?}",
            exact_end_hints
        );

        let empty_range_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(5))).unwrap()["result"]
            .as_array()
            .unwrap();
        assert!(
            empty_range_hints
                .iter()
                .all(|h| !h["label"].as_str().unwrap_or("").contains("bounds-check")),
            "Part 3 P2: empty range `[pos, pos]` at exact hint position must exclude bounds-check hint, got: {:?}",
            empty_range_hints
        );

        let incl_hints = msgs.iter().find(|m| m.get("id") == Some(&json!(6))).unwrap()["result"]
            .as_array()
            .unwrap();
        assert!(
            incl_hints
                .iter()
                .any(|h| h["label"].as_str().unwrap_or("").contains("bounds-check")),
            "Part 3 P2: range `[pos, pos + 1)` must include bounds-check hint, got: {:?}",
            incl_hints
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
