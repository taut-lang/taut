use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Cursor, Write};
use std::path::Path;
use std::process::{Command, Stdio};

fn has_live_lean4() -> bool {
    Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn frame_lsp(msg: &Value) -> Vec<u8> {
    let body = serde_json::to_string(msg).unwrap();
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn parse_lsp_messages(bytes: &[u8]) -> Vec<Value> {
    let mut cur = Cursor::new(bytes);
    let mut out = Vec::new();
    loop {
        let mut content_len: Option<usize> = None;
        loop {
            let mut line = String::new();
            let n = cur.read_line(&mut line).unwrap_or(0);
            if n == 0 {
                return out;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
                content_len = rest.trim().parse::<usize>().ok();
            }
        }
        let Some(len) = content_len else {
            return out;
        };
        let mut body = vec![0u8; len];
        if std::io::Read::read_exact(&mut cur, &mut body).is_err() {
            return out;
        }
        if let Ok(v) = serde_json::from_slice::<Value>(&body) {
            out.push(v);
        }
    }
}

fn run_lsp_session(cwd: &Path, cache_dir: &Path, messages: &[Value]) -> Vec<Value> {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let mut child = Command::new(taut_bin)
        .current_dir(cwd)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `taut lsp`");

    {
        let stdin = child.stdin.as_mut().expect("lsp stdin");
        for m in messages {
            stdin.write_all(&frame_lsp(m)).expect("write lsp frame");
        }
        stdin.flush().expect("flush lsp stdin");
    }
    let output = child.wait_with_output().expect("wait `taut lsp`");
    assert!(
        output.status.success(),
        "`taut lsp` exited non-zero: stderr=\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut rdr = BufReader::new(Cursor::new(&output.stdout));
    let mut raw = Vec::new();
    std::io::Read::read_to_end(&mut rdr, &mut raw).unwrap();
    parse_lsp_messages(&raw)
}

fn response_by_id<'a>(msgs: &'a [Value], id: u64) -> &'a Value {
    msgs.iter()
        .find(|m| m.get("id").and_then(|v| v.as_u64()) == Some(id))
        .unwrap_or_else(|| panic!("missing LSP response with id={} in {:?}", id, msgs))
}

#[test]
fn lsp_code_action_discharge_in_lean4_handles_codes_attributes_and_indentation() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_lsp_lean4_action_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&tmp).unwrap();
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"lsp_lean_act\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let src_path = tmp.join("codec.taut");
    let src = r#"import std.verify

@must_use
pub pure fn pack_u16(x Int) Int
    requires x >= 0
    ensures result == x + 1
{
    x + 2
}

pub alias Pos = Int where self > 0

pub record Boxed {
    val Int
}

impl Boxed {
    @must_use
    pub pure fn check_narrow(self, x Int) Pos {
        x.as!(Pos)
    }
}

@verify.lean(by = "omega")
pub pure fn already_lean(x Int) Int
    ensures result == x
{
    x
}
"#;
    fs::write(&src_path, src).unwrap();
    let canon = fs::canonicalize(&src_path).unwrap();
    let uri = format!("file://{}", canon.display());

    let attr_pack_line = src.lines().position(|l| l.trim() == "@must_use").unwrap();
    let pack_body_line = src.lines().position(|l| l.trim() == "x + 2").unwrap();
    let impl_attr_line = src
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("    @must_use"))
        .unwrap()
        .0;
    let narrow_cast_line = src.lines().position(|l| l.contains("x.as!(Pos)")).unwrap();
    let already_lean_body_line = src
        .lines()
        .enumerate()
        .filter(|(_, l)| l.trim() == "x")
        .last()
        .unwrap()
        .0;

    let reqs = vec![
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "rootUri": format!("file://{}", tmp.display()) } }),
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
        json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        }),
        // id 2: real V1004 / synthetic E0402 on top-level `pack_u16` (with existing `@must_use`!)
        json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": pack_body_line, "character": 0 },
                    "end": { "line": pack_body_line, "character": 10 }
                },
                "context": {
                    "diagnostics": [{
                        "code": "E0402",
                        "range": {
                            "start": { "line": pack_body_line, "character": 4 },
                            "end": { "line": pack_body_line, "character": 9 }
                        },
                        "message": "verification obligation failed"
                    }]
                }
            }
        }),
        // id 3: real E0410 on indented `impl Boxed` method `check_narrow` (4-space indent + `@must_use`)
        json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": narrow_cast_line, "character": 0 },
                    "end": { "line": narrow_cast_line, "character": 20 }
                },
                "context": { "diagnostics": [] }
            }
        }),
        // id 4: explicit E0415 diagnostic on `pack_u16`
        json!({
            "jsonrpc": "2.0", "id": 4, "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": pack_body_line, "character": 0 },
                    "end": { "line": pack_body_line, "character": 10 }
                },
                "context": {
                    "diagnostics": [{
                        "code": "E0415",
                        "range": {
                            "start": { "line": pack_body_line, "character": 4 },
                            "end": { "line": pack_body_line, "character": 9 }
                        },
                        "message": "refinement check failed"
                    }]
                }
            }
        }),
        // id 5: function ALREADY annotated with `@verify.lean` must NOT get a duplicate action
        json!({
            "jsonrpc": "2.0", "id": 5, "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": already_lean_body_line, "character": 0 },
                    "end": { "line": already_lean_body_line, "character": 10 }
                },
                "context": {
                    "diagnostics": [{
                        "code": "E0402",
                        "range": {
                            "start": { "line": already_lean_body_line, "character": 4 },
                            "end": { "line": already_lean_body_line, "character": 5 }
                        },
                        "message": "synthetic"
                    }]
                }
            }
        }),
        json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null }),
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
    ];

    let responses = run_lsp_session(&tmp, &cache_dir, &reqs);

    // Check id 2 (E0402 on top-level `pack_u16` with `@must_use`)
    let acts2 = response_by_id(&responses, 2)["result"].as_array().unwrap();
    let lean_act2 = acts2
        .iter()
        .find(|a| a["title"].as_str() == Some("Discharge in Lean 4 (@verify.lean)"))
        .unwrap_or_else(|| panic!("missing Lean 4 code action on E0402: {:?}", acts2));
    let edits2 = lean_act2["edit"]["changes"][&uri].as_array().unwrap();
    assert_eq!(edits2.len(), 1);
    assert_eq!(
        edits2[0]["range"]["start"]["line"].as_u64(),
        Some(attr_pack_line as u64),
        "attribute must be inserted cleanly ABOVE existing `@must_use` on line {}",
        attr_pack_line
    );
    assert_eq!(
        edits2[0]["newText"].as_str(),
        Some("@verify.lean(proof = \"proofs/codec_lemmas.lean\", theorem = \"pack_u16_proved\")\n")
    );

    // Check id 3 (real E0410 on indented method `check_narrow` with 4-space indent + `@must_use`)
    let acts3 = response_by_id(&responses, 3)["result"].as_array().unwrap();
    let lean_act3 = acts3
        .iter()
        .find(|a| a["title"].as_str() == Some("Discharge in Lean 4 (@verify.lean)"))
        .unwrap_or_else(|| panic!("missing Lean 4 code action on real E0410: {:?}", acts3));
    let edits3 = lean_act3["edit"]["changes"][&uri].as_array().unwrap();
    assert_eq!(edits3.len(), 1);
    assert_eq!(
        edits3[0]["range"]["start"]["line"].as_u64(),
        Some(impl_attr_line as u64),
        "method attribute must be inserted cleanly ABOVE indented `@must_use` on line {}",
        impl_attr_line
    );
    assert_eq!(
        edits3[0]["newText"].as_str(),
        Some("    @verify.lean(proof = \"proofs/codec_lemmas.lean\", theorem = \"check_narrow_proved\")\n"),
        "must preserve exact 4-space indentation of impl method"
    );

    // Check id 4 (E0415 triggers the exact same clean code action)
    let acts4 = response_by_id(&responses, 4)["result"].as_array().unwrap();
    assert!(
        acts4
            .iter()
            .any(|a| a["title"].as_str() == Some("Discharge in Lean 4 (@verify.lean)")),
        "expected Lean 4 code action on E0415, got: {:?}",
        acts4
    );

    // Check id 5 (already has `@verify.lean` -> must not emit duplicate action)
    let acts5 = response_by_id(&responses, 5)["result"].as_array().unwrap();
    assert!(
        !acts5
            .iter()
            .any(|a| a["title"].as_str() == Some("Discharge in Lean 4 (@verify.lean)")),
        "function already carrying `@verify.lean` must not emit duplicate code action: {:?}",
        acts5
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lsp_hover_displays_verify_lean_pending_and_cached_verified_badges() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_lsp_lean4_hover_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("hover_pkg");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"hover_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let src_path = pkg_dir.join("main.taut");
    let src = r#"import std.verify

@verify.lean(proof = "proofs/lemmas.lean", theorem = "sq_sum_proved")
pub pure fn sq_sum(x Int, y Int) Int
    ensures result == x * x + 2 * x * y + y * y
{
    (x + y) * (x + y)
}

pub fn use_sq(a Int, b Int) Int {
    sq_sum(a, b)
}
"#;
    fs::write(&src_path, src).unwrap();
    let canon = fs::canonicalize(&src_path).unwrap();
    let uri = format!("file://{}", canon.display());
    let fn_line = src.lines().position(|l| l.contains("pub pure fn sq_sum")).unwrap();
    let fn_col = src.lines().nth(fn_line).unwrap().find("sq_sum").unwrap() + 1;
    let call_line = src.lines().position(|l| l.contains("sq_sum(a, b)")).unwrap();
    let call_col = src.lines().nth(call_line).unwrap().find("sq_sum").unwrap() + 1;

    // Phase 1: Proof file missing -> Hover MUST show pending verification + theorem name!
    let reqs_pending = vec![
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "rootUri": format!("file://{}", pkg_dir.display()) } }),
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
        json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
        }),
        json!({
            "jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri }, "position": { "line": fn_line, "character": fn_col } }
        }),
        json!({
            "jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
            "params": { "textDocument": { "uri": uri }, "position": { "line": call_line, "character": call_col } }
        }),
        json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null }),
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
    ];
    let resp_pending = run_lsp_session(&pkg_dir, &cache_dir, &reqs_pending);
    let hover_decl_pending = response_by_id(&resp_pending, 2)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on sq_sum decl");
    assert!(
        hover_decl_pending.contains("Lean 4 bridge attached (pending verification)")
            && hover_decl_pending.contains("sq_sum_proved"),
        "expected pending Lean 4 hover badge with target theorem name, got:\n{}",
        hover_decl_pending
    );
    let hover_call_pending = response_by_id(&resp_pending, 3)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on sq_sum call");
    assert!(
        hover_call_pending.contains("Lean 4 bridge attached (pending verification)")
            && hover_call_pending.contains("sq_sum_proved"),
        "expected pending Lean 4 hover badge at call site too, got:\n{}",
        hover_call_pending
    );

    if !has_live_lean4() {
        eprintln!("SKIP certified Lean 4 hover check: `lean` binary not found on PATH");
        let _ = fs::remove_dir_all(&tmp);
        return;
    }

    // Phase 2: Scaffold & write a valid Lean 4 proof, certify via `taut check` (populates lean_certs),
    // then open in a fresh `taut lsp` session and verify Hover displays the cached verified badge!
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let scaffold = Command::new(taut_bin)
        .current_dir(&pkg_dir)
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args(["prove", "--lean"])
        .output()
        .expect("run `taut prove --lean`");
    assert!(
        scaffold.status.success(),
        "taut prove --lean failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&scaffold.stdout),
        String::from_utf8_lossy(&scaffold.stderr)
    );
    let proof_file = pkg_dir.join("proofs/lemmas.lean");
    let raw_skel = fs::read_to_string(&proof_file).expect("read scaffolded lemmas.lean");
    let proved = raw_skel.replace(
        "  sorry",
        "  dsimp only [TautObligation.sq_sum_ensures]\n  intro x y\n  dsimp only [sq_sum]\n  grind",
    );
    fs::write(&proof_file, proved).unwrap();

    let check_out = Command::new(taut_bin)
        .current_dir(&pkg_dir)
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args(["check", "main.taut"])
        .output()
        .expect("run `taut check`");
    assert!(
        check_out.status.success(),
        "`taut check` must certify `@verify.lean` proof:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );

    // Fresh LSP session reads the verified `lean_certs` cache -> Hover shows Verified badge!
    let resp_certified = run_lsp_session(&pkg_dir, &cache_dir, &reqs_pending);
    let hover_decl_ok = response_by_id(&resp_certified, 2)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on certified sq_sum");
    assert!(
        hover_decl_ok.contains("Verified via Lean 4 (0 sorry, cached)")
            && hover_decl_ok.contains("sq_sum_proved"),
        "expected cached Lean 4 verified hover badge, got:\n{}",
        hover_decl_ok
    );
    let hover_call_ok = response_by_id(&resp_certified, 3)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on certified sq_sum call");
    assert!(
        hover_call_ok.contains("Verified via Lean 4 (0 sorry, cached)"),
        "expected cached Lean 4 verified hover badge at call site, got:\n{}",
        hover_call_ok
    );

    // Phase 3: Negative control — tamper `.lean` file with `sorry` -> Hover MUST revert to pending!
    fs::write(&proof_file, &raw_skel).unwrap();
    let resp_tampered = run_lsp_session(&pkg_dir, &cache_dir, &reqs_pending);
    let hover_tampered = response_by_id(&resp_tampered, 2)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on tampered sq_sum");
    assert!(
        hover_tampered.contains("Lean 4 bridge attached (pending verification)")
            && !hover_tampered.contains("Verified via Lean 4"),
        "tampering .lean file with `sorry` MUST fail closed hover badge back to pending, got:\n{}",
        hover_tampered
    );

    let _ = fs::remove_dir_all(&tmp);
}
