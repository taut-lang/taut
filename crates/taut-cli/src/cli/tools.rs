use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

pub(crate) fn cmd_new(args: &[String]) -> ExitCode {
    let mut name_opt: Option<&str> = None;
    let mut template = "cli";
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--template" | "-t" if i + 1 < args.len() => {
                template = args[i + 1].as_str();
                i += 2;
            }
            "--web" => {
                template = "web";
                i += 1;
            }
            "--lib" => {
                template = "lib";
                i += 1;
            }
            "--cli" => {
                template = "cli";
                i += 1;
            }
            "--gpui" => {
                template = "gpui";
                i += 1;
            }
            "--game" => {
                template = "game";
                i += 1;
            }
            "--openui-web" => {
                template = "openui-web";
                i += 1;
            }
            "--tui" => {
                template = "tui";
                i += 1;
            }
            "--gpu" => {
                template = "gpu";
                i += 1;
            }
            s if !s.starts_with('-') && name_opt.is_none() => {
                name_opt = Some(s);
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(name) = name_opt else {
        eprintln!("usage: taut new <project_dir> [--template cli|lib|web|gpui|game|openui-web|tui|gpu]");
        return ExitCode::from(2);
    };
    let dir = PathBuf::from(name);
    let pkg_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("taut_app");
    if let Err(e) = fs::create_dir_all(&dir) {
        eprintln!("failed to create `{}`: {}", dir.display(), e);
        return ExitCode::from(1);
    }
    let manifest = format!(
        "[package]\nname = \"{}\"\nversion = \"0.1.0\"\n",
        pkg_name
    );
    let _ = fs::write(dir.join("taut.toml"), manifest);
    match template {
        "lib" => {
            let lib_src = format!(
                "// {} — Verified Taut Library\n\npub alias Positive = Int where self > 0\n\npub pure fn add_pos(a Positive, b Positive) Positive {{\n    a + b\n}}\n",
                pkg_name
            );
            let test_src = "@test fn test_add_pos() {\n    assert add_pos(2, 3) == 5\n}\n";
            let _ = fs::write(dir.join("lib.taut"), lib_src);
            let _ = fs::write(dir.join("lib_test.taut"), test_src);
        }
        "web" => {
            let web_src = format!(
                "// {} — Taut Web Service\nimport taut_web as web\nimport taut_web.app.{{WebApp, mount_annotated_routes}}\nimport taut_web.{{Context}}\nimport std.net.http.{{HttpRequest, HttpResponse}}\n\n@web.get(\"/health\")\npub pure fn health(ctx Context) HttpResponse {{\n    ctx.ok(\"ok\")\n}}\n\nmount_annotated_routes!()\n\npub fn main() Int {{\n    let app = mount_routes(WebApp.new())\n    let h = app.into_handler()\n    let req = HttpRequest {{ method = \"GET\", target = \"/health\", path = \"/health\", query = \"\", headers = [], body = \"\", keep_alive = true }}\n    h(req).status\n}}\n",
                pkg_name
            );
            let test_src = "@test fn test_health() {\n    assert main() == 200\n}\n";
            let _ = fs::write(dir.join("main.taut"), web_src);
            let _ = fs::write(dir.join("main_test.taut"), test_src);
        }
        "gpui" => {
            let gpui_src = format!(
                "// {} — Native Apple Silicon Metal Desktop App (`taut-gpui`)\n// Build & run:\n//   taut build -o target/{} main.taut && ./target/{}\nimport std.core as types\nimport taut_ui.vdom as vd\nimport taut_ui.openui\nimport taut_ui.layout\nimport taut_ui.scene as scn\nimport taut_ui.scene.{{SceneQuad}}\nimport std.os.env.{{Env}}\nimport taut_gpu.window\n\npure fn push_q(inout buf List[Float32], q SceneQuad) {{\n    buf = push(buf, q.x)\n    buf = push(buf, q.y)\n    buf = push(buf, q.w)\n    buf = push(buf, q.h)\n    buf = push(buf, q.r)\n    buf = push(buf, q.g)\n    buf = push(buf, q.b)\n    buf = push(buf, q.a)\n    buf = push(buf, q.radius)\n    buf = push(buf, q.border_w)\n    buf = push(buf, q.br)\n    buf = push(buf, q.bg)\n}}\n\npub fn main() Int {{\n    let src = \"root = Card([hdr, row])\\nhdr = Header(\\\"{}\\\", \\\"Native Metal GPUI + R8 Glyph Atlas\\\")\\nrow = Row([m1, m2])\\nm1 = Metric(\\\"FPS\\\", \\\"120Hz\\\", \\\"VSync\\\")\\nm2 = Metric(\\\"Leaks\\\", \\\"0\\\", \\\"Perceus\\\")\\n\"\n    let doc = openui.openui_parse_stream(src, true)\n    let vdom = openui.openui_to_vdom(doc, vd.ui_store_new())\n    let boxes = layout.layout_vdom(vdom, 760.0, 440.0)\n    let scene = scn.layout_to_scene(boxes, 760, 440)\n    let smoke = match Env.get(\"TAUT_GUI_SMOKE\") {{\n        Some(v) => v == \"1\"\n        None => false\n    }}\n    if !window.win_open(\"{}\", 760, 440, smoke) {{ return 1 }}\n    var qf List[Float32] = []\n    var i = 0\n    while i < len(scene.quads) {{\n        push_q(qf, scene.quads[i])\n        i += 1\n    }}\n    window.win_begin_text()\n    window.win_draw_text(\"{} — Ready on \" ++ window.win_gpu_name(), 32, 24, 18, true, 248, 250, 252)\n    if smoke {{\n        discard window.win_save_png(qf, len(scene.quads), 11, 17, 32, \"/tmp/{}_preview.png\")\n        return 0\n    }}\n    discard window.win_present(qf, len(scene.quads), 11, 17, 32)\n    var running = true\n    while running {{\n        let ev = window.win_poll_event(16)\n        if ev.kind == 3 || (ev.kind == 1 && (ev.a == 27 || ev.a == 113)) {{ running = false }}\n    }}\n    0\n}}\n",
                pkg_name, pkg_name, pkg_name, pkg_name, pkg_name, pkg_name, pkg_name
            );
            let _ = fs::write(dir.join("main.taut"), gpui_src);
        }
        "game" => {
            let game_src = format!(
                "// {} — Zero-GC 120 FPS Verified SoA ECS Game Loop (`@mem.fip` + `taut_ui.scene`)\nimport std.mem\nimport std.core as ty\nimport taut_ui.scene.{{SceneQuad}}\n\npub record EcsWorld {{\n    px   List[Float]\n    py   List[Float]\n    vx   List[Float]\n    vy   List[Float]\n    size Int\n}} where size > 0 && len(px) == size && len(py) == size && len(vx) == size && len(vy) == size\n\n@mem.fip\npub pure fn tick_world(inout w EcsWorld, dt ty.FiniteFloat, width Float, height Float)\n    requires dt > 0.0 && dt <= 0.1 && is_finite(width) && width > 0.0 && is_finite(height) && height > 0.0\n{{\n    var i = 0\n    while i < w.size\n        invariant 0 <= i && i <= w.size\n        invariant len(w.px) == w.size && len(w.py) == w.size\n        invariant len(w.vx) == w.size && len(w.vy) == w.size\n    {{\n        var nx = w.px[i] + w.vx[i] * dt\n        var ny = w.py[i] + w.vy[i] * dt\n        var nvx = w.vx[i]\n        var nvy = w.vy[i]\n        if nx < 0.0 {{\n            nx = 0.0\n            nvx = -nvx\n        }} else if nx > width {{\n            nx = width\n            nvx = -nvx\n        }}\n        if ny < 0.0 {{\n            ny = 0.0\n            nvy = -nvy\n        }} else if ny > height {{\n            ny = height\n            nvy = -nvy\n        }}\n        w.px[i] = nx\n        w.py[i] = ny\n        w.vx[i] = nvx\n        w.vy[i] = nvy\n        i += 1\n    }}\n}}\n\npub pure fn build_sprite_quads(w EcsWorld) List[SceneQuad] {{\n    var quads List[SceneQuad] = []\n    var i = 0\n    while i < w.size {{\n        quads = push(quads, SceneQuad {{\n            x = w.px[i] as Float32, y = w.py[i] as Float32,\n            w = 8.0 as Float32, h = 8.0 as Float32,\n            r = 0.35 as Float32, g = 0.85 as Float32, b = 1.0 as Float32, a = 1.0 as Float32,\n            radius = 2.0 as Float32, border_w = 0.0 as Float32,\n            br = 0.0 as Float32, bg = 0.0 as Float32\n        }})\n        i += 1\n    }}\n    quads\n}}\n\npub fn main() Int {{\n    let n = 64\n    var w = EcsWorld {{\n        px = List.filled(n, 320.0),\n        py = List.filled(n, 240.0),\n        vx = List.filled(n, 120.0),\n        vy = List.filled(n, 85.0),\n        size = n\n    }}\n    var frame = 0\n    while frame < 120 {{\n        tick_world(w, 0.008333, 1280.0, 720.0)\n        frame += 1\n    }}\n    let quads = build_sprite_quads(w)\n    print(f\"{}: simulated 120 frames x {{len(quads)}} entities with 0 GC pauses\")\n    0\n}}\n",
                pkg_name, pkg_name
            );
            let test_src = "@test fn test_game_ecs_frame_loop() {\n    assert main() == 0\n}\n";
            let _ = fs::write(dir.join("main.taut"), game_src);
            let _ = fs::write(dir.join("main_test.taut"), test_src);
        }
        "openui-web" => {
            let wasm_src = format!(
                "// {} — OpenUI + Wasm32 Surgical VDOM Kernel\n// Build:\n//   taut build --target wasm32 --emit-mjs dist/app.mjs -o dist/app.wasm main.taut\nimport std.core as types\nimport taut_ui.vdom as vd\nimport taut_ui.openui\n\n@ffi.export\npub pure fn render_openui_html(src Text, value Text) Text {{\n    let doc = openui.openui_parse_stream(src, true)\n    let store = vd.ui_store_set(vd.ui_store_new(), \"val\", value)\n    vd.vnode_to_html(openui.openui_to_vdom(doc, store))\n}}\n\n@ffi.export\npub pure fn diff_openui_json(src Text, old_val Text, new_val Text) Text {{\n    let doc = openui.openui_parse_stream(src, true)\n    let t1 = openui.openui_to_vdom(doc, vd.ui_store_set(vd.ui_store_new(), \"val\", old_val))\n    let t2 = openui.openui_to_vdom(doc, vd.ui_store_set(vd.ui_store_new(), \"val\", new_val))\n    vd.patches_to_json(vd.diff_vdom(t1, t2))\n}}\n\npub fn main() Int {{ 0 }}\n",
                pkg_name
            );
            let html_src = format!(
                "<!doctype html>\n<html><head><meta charset=\"utf-8\"/><title>{} — Taut OpenUI Web</title></head>\n<body style=\"background:#0b1120;color:#e2e8f0;font-family:system-ui;padding:24px\">\n<h1>{} (Taut Wasm32 OpenUI)</h1>\n<div id=\"app\">Build with <code>taut build --target wasm32 --emit-mjs dist/app.mjs -o dist/app.wasm main.taut</code></div>\n<script type=\"module\">\nimport {{ loadTautWasm }} from './dist/app.mjs';\nconst api = await loadTautWasm(await (await fetch('./dist/app.wasm')).arrayBuffer());\nconst src = 'root = Card([hdr, m1])\\nhdr = Header(\"{}\", \"Wasm32 ESM Bridge\")\\nm1 = Metric(\"Live\", $val, \"+100%\")\\n';\ndocument.getElementById('app').innerHTML = api.render_openui_html(src, '42');\n</script>\n</body></html>\n",
                pkg_name, pkg_name, pkg_name
            );
            let _ = fs::write(dir.join("main.taut"), wasm_src);
            let _ = fs::write(dir.join("index.html"), html_src);
        }
        "tui" => {
            let tui_src = format!(
                "// {} — Verified Double-Buffered ANSI TUI App\nimport std.core as types\nimport taut_ui.vdom\nimport taut_ui.openui\nimport taut_ui.tui\n\npub fn main() Int {{\n    let src = \"root = Card([hdr, row])\\nhdr = Header(\\\"{}\\\", \\\"OpenUI -> VDOM -> Double-Buffered TUI\\\")\\nrow = Row([m1, m2])\\nm1 = Metric(\\\"Status\\\", $status, \\\"OK\\\")\\nm2 = Metric(\\\"Leaks\\\", \\\"0\\\", \\\"Perceus\\\")\\n\"\n    let doc = openui.openui_parse_stream(src, true)\n    let b1 = tui.render_vdom_to_tui(openui.openui_to_vdom(doc, vdom.ui_store_set(vdom.ui_store_new(), \"status\", \"BOOT\")), 64, 14)\n    let b2 = tui.render_vdom_to_tui(openui.openui_to_vdom(doc, vdom.ui_store_set(vdom.ui_store_new(), \"status\", \"LIVE\")), 64, 14)\n    let diff = tui.tui_diff_ansi(b1, b2)\n    print(tui.tui_buffer_to_plain_text(b2))\n    print(\"ANSI minimal diff bytes = \" ++ Text.from_int(len(diff)))\n    0\n}}\n",
                pkg_name, pkg_name
            );
            let test_src = "@test fn test_tui_main() {\n    assert main() == 0\n}\n";
            let _ = fs::write(dir.join("main.taut"), tui_src);
            let _ = fs::write(dir.join("main_test.taut"), test_src);
        }
        "gpu" => {
            let gpu_src = format!(
                "// {} — Single-Source Declarative GPU Compute App (`@gpu.kernel` + `@gpu.graph`)\n// Emit MSL + WGSL + Browser WebGPU ESM:\n//   taut build --emit-msl dist/kernels.metal --emit-wgsl dist/kernels.wgsl --emit-webgpu dist/gpu.mjs -o target/{} main.taut\n\n@gpu.struct\npub record ScaleParams {{\n    n    UInt32\n    gain Float32\n}}\n\n@gpu.kernel(\"elementwise\")\npub pure fn scale_bias(x List[Float32], bias List[Float32], inout out List[Float32], total UInt32) {{\n    let i = gpu_global_id_x() as Int\n    if i < (total as Int) {{\n        out[i] = x[i] + bias[i]\n    }}\n}}\n\n@gpu.kernel(\"elementwise\")\npub pure fn relu_clamp(x List[Float32], inout out List[Float32], total UInt32) {{\n    let i = gpu_global_id_x() as Int\n    if i < (total as Int) {{\n        let v = x[i]\n        out[i] = if v > (0.0 as Float32) {{ v }} else {{ 0.0 as Float32 }}\n    }}\n}}\n\n@gpu.graph\npub pure fn fused_pipeline(x List[Float32], bias List[Float32], total UInt32) List[Float32] {{\n    var biased List[Float32] = List.filled(16, 0.0 as Float32)\n    var out List[Float32] = List.filled(16, 0.0 as Float32)\n    scale_bias(x, bias, biased, total)\n    relu_clamp(biased, out, total)\n    out\n}}\n\npub fn main() Int {{\n    print(\"{}: verified @gpu.kernel (E0842/E0843) & fused @gpu.graph ready for MSL/WGSL/WebGPU!\")\n    0\n}}\n",
                pkg_name, pkg_name, pkg_name
            );
            let test_src = "@test fn test_gpu_main() {\n    assert main() == 0\n}\n";
            let _ = fs::write(dir.join("main.taut"), gpu_src);
            let _ = fs::write(dir.join("main_test.taut"), test_src);
        }
        "cli" => {
            let cli_src = format!(
                "// {} — Verified Taut CLI Application\n\npub alias Range[LO Int, HI Int] = Int where self >= LO && self <= HI\n\npub pure fn clamp_score(x Range[0, 100]) Range[0, 200] {{\n    x * 2\n}}\n\npub fn main() Int {{\n    clamp_score(21)\n}}\n",
                pkg_name
            );
            let test_src = "@test fn test_clamp_score() {\n    assert clamp_score(21) == 42\n}\n";
            let _ = fs::write(dir.join("main.taut"), cli_src);
            let _ = fs::write(dir.join("main_test.taut"), test_src);
        }
        other => {
            eprintln!("unknown template `{}` (expected cli|lib|web|gpui|game|openui-web|tui|gpu)", other);
            return ExitCode::from(2);
        }
    }
    println!("Created Taut `{}` project -> `{}`", template, dir.display());
    ExitCode::SUCCESS
}

pub(crate) fn format_taut_source(src: &str) -> String {
    taut_syntax::format_taut_source(src)
}

fn collect_fmt_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| format!("error reading dir `{}`: {}", path.display(), e))?
            .filter_map(|e| e.ok().map(|ent| ent.path()))
            .collect();
        entries.sort();
        for p in entries {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if matches!(
                name,
                ".git" | "target" | ".taut-cache" | ".tenon-cache" | "node_modules" | ".venv"
            ) {
                continue;
            }
            if p.is_dir() {
                collect_fmt_files(&p, out)?;
            } else if p.extension().and_then(|e| e.to_str()) == Some("taut") {
                out.push(p);
            }
        }
        return Ok(());
    }
    Err(format!("path `{}` does not exist", path.display()))
}

pub(crate) fn cmd_fmt(args: &[String]) -> ExitCode {
    let check_only = args.iter().any(|a| a == "--check");
    let raw_paths: Vec<&String> = args.iter().filter(|a| !a.starts_with('-')).collect();
    if raw_paths.is_empty() {
        eprintln!("usage: taut fmt <file-or-dir>... [--check]");
        return ExitCode::from(2);
    }
    let mut files = Vec::new();
    for raw in raw_paths {
        if let Err(e) = collect_fmt_files(Path::new(raw), &mut files) {
            eprintln!("{}", e);
            return ExitCode::from(1);
        }
    }
    let mut dirty = false;
    for file in files {
        let src = match fs::read_to_string(&file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error reading `{}`: {}", file.display(), e);
                return ExitCode::from(1);
            }
        };
        if let Err(e) = taut_syntax::parse_with_file_id(&src, 0) {
            eprintln!("syntax error in `{}`: {}", file.display(), e);
            return ExitCode::from(1);
        }
        let formatted = format_taut_source(&src);
        if formatted != src {
            if check_only {
                eprintln!("would reformat `{}`", file.display());
                dirty = true;
            } else {
                if let Err(e) = fs::write(&file, &formatted) {
                    eprintln!("error writing `{}`: {}", file.display(), e);
                    return ExitCode::from(1);
                }
                println!("Formatted `{}`", file.display());
            }
        }
    }
    if dirty {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

