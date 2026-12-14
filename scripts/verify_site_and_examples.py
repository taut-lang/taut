#!/usr/bin/env python3
"""CI verifier for README.md examples, website AI/Cookbook snippets,
Playground WASM presets, and the Browser Multilingual AI Demo (`site/ai-demo/`)."""

import html
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TAUT_BIN = Path(os.environ.get("TAUT_BIN", str(ROOT / "target/release/taut")))


def run_taut_check(label: str, source: str) -> None:
    src = source if "fn main" in source else (source + "\npub fn main() Int { 0 }\n")
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / f"{label}.taut"
        p.write_text(src, encoding="utf-8")
        r = subprocess.run([str(TAUT_BIN), "check", str(p)], capture_output=True, text=True)
        first = (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or [""])[0]
        if r.returncode != 0:
            raise RuntimeError(f"{label} failed `taut check`:\n{r.stdout}\n{r.stderr}")
        print(f"  [OK] {label}: {first}")


def verify_generated_site_in_sync() -> None:
    print("0. Verifying auto-generated site/ & README.md sections match live compiler/stdlib/benchmark sources...")
    r = subprocess.run(
        [sys.executable, str(ROOT / "scripts/sync_site.py"), "--check"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"`scripts/sync_site.py --check` failed:\n{r.stdout}\n{r.stderr}")
    for line in r.stdout.strip().splitlines():
        if "CHECK PASSED" in line:
            print(f"  [OK] {line.strip()}")


def verify_readme_examples() -> None:
    print("1. Verifying ALL Taut code blocks across README.md, docs/, site/, and examples/literate/ via `taut doctest`...")
    r = subprocess.run(
        [str(TAUT_BIN), "doctest", "--verbose", "README.md", "docs", "site", "examples/literate"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"`taut doctest` failed:\n{r.stdout}\n{r.stderr}")
    for line in r.stdout.strip().splitlines():
        if line.startswith("Doctest PASSED") or line.strip().startswith("[OK]"):
            print(f"  {line.strip()}")


def verify_website_cookbook_ai_examples() -> None:
    print("2. Verifying negative control referenced by Cookbook & Overview (`bad_nn_shape.taut`)...")
    # Also verify negative control referenced by Cookbook & Overview still fails closed
    bad = ROOT / "examples/showcase/bad_nn_shape.taut"
    r = subprocess.run([str(TAUT_BIN), "check", str(bad)], capture_output=True, text=True)
    assert r.returncode != 0 and "E0440" in (r.stdout + r.stderr), (
        f"Expected bad_nn_shape.taut to fail with E0440, got rc={r.returncode}"
    )
    print("  [OK] cookbook negative control `bad_nn_shape.taut` fails closed with E0440")


def verify_site_links_and_js() -> None:
    print("3. Verifying all site/*.js syntax, links, and lossless TautHighlight...")
    for js in sorted((ROOT / "site").rglob("*.js")):
        subprocess.run(["node", "--check", str(js)], check=True)
    print("  [OK] All site/*.js pass `node --check`")

    html_files = sorted((ROOT / "site").rglob("*.html"))
    broken = []
    broken_repo_links = []
    repo_prefix = "https://github.com/taut-lang/taut/"
    for hf in html_files:
        txt = hf.read_text(encoding="utf-8")
        for m in re.finditer(r'(?:href|src)="([^"]+)"', txt):
            url = m.group(1)
            if url.startswith(repo_prefix):
                rest = url[len(repo_prefix):].split("#")[0].split("?")[0]
                for kind in ("blob/main/", "tree/main/"):
                    if rest.startswith(kind):
                        rel_path = rest[len(kind):]
                        if rel_path and not (ROOT / rel_path).exists():
                            broken_repo_links.append((str(hf.relative_to(ROOT)), rel_path))
                continue
            if url.startswith(("http://", "https://", "mailto:", "#", "javascript:")):
                continue
            path_part = url.split("#")[0].split("?")[0]
            if not path_part:
                continue
            target = (hf.parent / path_part).resolve()
            if target.is_dir():
                target = target / "index.html"
            if not target.exists():
                broken.append((str(hf.relative_to(ROOT)), url))
    assert not broken, f"Broken relative site links: {broken}"
    assert not broken_repo_links, f"Broken GitHub main repo links in site/: {broken_repo_links}"
    print(f"  [OK] {len(html_files)} HTML pages checked: 0 broken relative or GitHub main links")

    subprocess.run(
        [
            "node",
            "-e",
            """
const fs = require("fs"), vm = require("vm");
const sb = { window: {}, document: { querySelectorAll: () => [], getElementById: () => null } };
vm.runInNewContext(fs.readFileSync("site/site.js", "utf8"), sb);
const hl = sb.window.TautHighlight;
if (!hl) throw new Error("Missing window.TautHighlight");
for (const [lang, sample] of [
  ["taut", "import taut_nn\\npub pure fn f(x Matrix[4, 8]) Int { 0 }\\n"],
  ["python", "import torch\\ndef proj(x, w):\\n    # shape\\n    return x @ w\\n"],
  ["shell", "taut check examples/refinements/percent.taut\\n"],
]) {
  const out = hl.highlight(sample, lang);
  const plain = out.replace(/<[^>]+>/g, "").replace(/&lt;/g,"<").replace(/&gt;/g,">").replace(/&amp;/g,"&");
  if (plain !== sample) throw new Error("Lossy highlight for " + lang);
}
console.log("  [OK] TautHighlight lossless across taut, python, shell");
""",
        ],
        cwd=ROOT,
        check=True,
    )


def verify_playground_wasm() -> None:
    print("4. Verifying all Playground presets in Pure-Taut `site/playground/taut_playground.wasm`...")
    wasm_path = ROOT / "site/playground/taut_playground.wasm"
    if not wasm_path.is_file():
        print("  [BUILD] `site/playground/taut_playground.wasm` not present (gitignored); building fresh from Pure-Taut...")
        subprocess.run(["bash", str(ROOT / "scripts/build_wasm_playground.sh")], cwd=ROOT, check=True)
    subprocess.run(
        [
            "node",
            "-e",
            """
const fs = require("fs"), vm = require("vm");
const wasmBytes = fs.readFileSync("site/playground/taut_playground.wasm");
const TautWasm = require("./site/playground/wasm-client.js");
const sb = { window: {} };
vm.runInNewContext(fs.readFileSync("site/playground/presets.js", "utf8"), sb);
const presets = sb.window.TAUT_PRESETS;
if (!presets || presets.length !== 13) throw new Error("Expected 13 TAUT_PRESETS, got " + (presets ? presets.length : 0));
(async () => {
  const mod = await WebAssembly.compile(wasmBytes);
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    throw new Error("Expected 0 Wasm32 imports, got: " + JSON.stringify(imports));
  }
  const exportsList = WebAssembly.Module.exports(mod);
  const exportNames = new Set();
  for (const ex of exportsList) {
    if (exportNames.has(ex.name)) throw new Error("Duplicate Wasm32 export: " + ex.name);
    exportNames.add(ex.name);
  }
  const instance = await WebAssembly.instantiate(mod, {});
  const ex = instance.exports;
  const mainRc = Number(ex.main());
  if (mainRc !== 0) throw new Error("Wasm32 main() self-check failed with rc=" + mainRc);

  const info = TautWasm.execOnInstance(instance, { action: "info" });
  if (!info.ok || info.engine !== "taut-playground-pure" || info.preset_count !== 13) {
    throw new Error("WASM info failed: " + JSON.stringify(info));
  }

  for (const p of presets) {
    const res = TautWasm.execOnInstance(instance, { action: "check", source: p.source });
    if (p.id === "ghost-leak") {
      if (res.ok || !JSON.stringify(res).includes("E0703") || res.banner_verdict !== "err") {
        throw new Error("ghost-leak must fail closed with E0703: " + JSON.stringify(res));
      }
    } else if (!res.ok || res.banner_verdict !== "ok") {
      throw new Error(`Preset ${p.id} failed: ` + JSON.stringify(res));
    }
    if (p.id === "zero-annot-safety") {
      if (!res.summary || !(res.summary.bounds_checks_elided >= 2 && res.summary.farkas_kernel_audited >= 2)) {
        throw new Error("zero-annot-safety expected bounds>=2, farkas>=2, got " + JSON.stringify(res.summary));
      }
    }
    if (p.id === "refinements") {
      if (!res.summary || !(res.summary.farkas_kernel_audited >= 5 && res.summary.bv_certified >= 1)) {
        throw new Error("refinements expected farkas>=5, bv>=1, got " + JSON.stringify(res.summary));
      }
    }
  }

  // taut#274: Percent remaining(110) must fail closed with E0414 (NEVER "L0 Proofs Passed")
  const badPct = "pub pure fn remaining(used Int) Int\\n    requires used >= 0 && used <= 110\\n    ensures result >= 0 && result <= 100\\n{\\n    100 - used\\n}\\n";
  const rBad = TautWasm.execOnInstance(instance, { action: "check", source: badPct });
  if (rBad.ok || !JSON.stringify(rBad).includes("E0414") || rBad.banner_verdict !== "err" || JSON.stringify(rBad).includes("L0 Proofs Passed")) {
    throw new Error("taut#274 Percent remaining(110) failed closed check: " + JSON.stringify(rBad));
  }

  // Format + MIR smoke checks
  const sampleSrc = "pub pure fn id(x Int) Int { x }\\n";
  const rFmt = TautWasm.execOnInstance(instance, { action: "format", source: sampleSrc });
  if (!rFmt.ok || !rFmt.formatted || !rFmt.formatted.includes("pub pure fn id(")) {
    throw new Error("format failed: " + JSON.stringify(rFmt));
  }
  const rMir = TautWasm.execOnInstance(instance, { action: "mir", source: sampleSrc });
  if (!rMir.ok || !rMir.mir_verified || !rMir.mir_text || !rMir.mir_text.includes("fn @id(")) {
    throw new Error("mir failed: " + JSON.stringify(rMir));
  }

  const live = ex.taut_wasm_live_objects ? Number(ex.taut_wasm_live_objects()) : 0;
  if (live !== 0) {
    throw new Error("Wasm32 Perceus leak detected: live_objects=" + live);
  }
  console.log(`  [OK] ${presets.length}/${presets.length} Pure-Taut Wasm32 Playground presets + taut#274 + format + MIR verified (0 imports, live_objects=0)`);
})();
""",
        ],
        cwd=ROOT,
        check=True,
    )


def verify_browser_ai_demo() -> None:
    print("5. Verifying 100% Taut-Compiled Browser AI Demo (`site/ai-demo/`)...")
    ai_dir = ROOT / "site/ai-demo"
    if not (ai_dir / "taut_ai_engine.wasm").is_file():
        print("  [BUILD] `site/ai-demo/taut_ai_engine.wasm` not present (gitignored); compiling fresh Wasm32 SIMD engine...")
        subprocess.run(
            [
                str(TAUT_BIN),
                "build",
                "--target",
                "wasm32",
                "--opt",
                "O3",
                "-o",
                str(ai_dir / "taut_ai_engine.wasm"),
                "examples/browser_ai/taut_wasm_engine.taut",
            ],
            cwd=ROOT,
            check=True,
        )
    required_files = [
        "index.html",
        "ai-demo.js",
        "ai-worker.js",
        "taut_ai_engine.wasm",
        "taut_ai_engine.mjs",
        "taut_ai_kernels.wgsl",
        "taut_ai_gpu.mjs",
        "taut_meta.json",
        "sources/taut_llm_kernels.taut",
        "sources/taut_wasm_engine.taut",
    ]
    for name in required_files:
        p = ai_dir / name
        assert p.is_file(), f"Missing required Taut AI Demo artifact: {p}"

    # Verify taut_meta.json is lightweight (< 4 KB, zero inline WGSL/source duplication!)
    meta_size = (ai_dir / "taut_meta.json").stat().st_size
    assert meta_size < 4096, f"taut_meta.json bloated ({meta_size}B): must not embed inline sources"
    assert (ai_dir / "sources/taut_llm_kernels.taut").read_bytes() == (
        ROOT / "examples/browser_ai/taut_llm_kernels.taut"
    ).read_bytes(), "site/ai-demo/sources/taut_llm_kernels.taut drifted from examples/browser_ai/"
    assert (ai_dir / "sources/taut_wasm_engine.taut").read_bytes() == (
        ROOT / "examples/browser_ai/taut_wasm_engine.taut"
    ).read_bytes(), "site/ai-demo/sources/taut_wasm_engine.taut drifted from examples/browser_ai/"

    # Anti-drift: re-emit WGSL from examples/browser_ai/taut_llm_kernels.taut and assert exact match
    with tempfile.TemporaryDirectory() as td:
        fresh_wgsl = Path(td) / "fresh.wgsl"
        fresh_bin = Path(td) / "fresh_bin"
        subprocess.run(
            [
                str(TAUT_BIN),
                "build",
                "--opt",
                "O2",
                "--emit-wgsl",
                str(fresh_wgsl),
                "-o",
                str(fresh_bin),
                "examples/browser_ai/taut_llm_kernels.taut",
            ],
            cwd=ROOT,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert fresh_wgsl.read_bytes() == (ai_dir / "taut_ai_kernels.wgsl").read_bytes(), (
            "site/ai-demo/taut_ai_kernels.wgsl drifted from live compiler output! Run `bash scripts/build_site_ai_demo.sh`."
        )

    wasm_size = (ai_dir / "taut_ai_engine.wasm").stat().st_size
    assert 8_000 <= wasm_size <= 131_072, f"Unexpected taut_ai_engine.wasm size: {wasm_size} bytes"

    wgsl_src = (ai_dir / "taut_ai_kernels.wgsl").read_text(encoding="utf-8")
    assert "enable f16;" not in wgsl_src and "enable subgroups;" not in wgsl_src, (
        "site/ai-demo/taut_ai_kernels.wgsl must stay zero-extension portable WGSL"
    )
    for kernel_name in (
        "k_embed_q4_0",
        "k_embed_q8_0",
        "k_rmsnorm",
        "k_q4_0_gemv",
        "k_q4_1_gemv",
        "k_q8_0_gemv",
        "k_add_vec",
        "k_rope_kv",
        "k_gqa_attn",
        "k_swiglu",
        "k_argmax_s1",
        "k_argmax_s2",
    ):
        assert f"fn {kernel_name}(" in wgsl_src, f"Missing WGSL kernel `{kernel_name}`"

    # Zero external ML runtime dependencies (no ONNX Runtime, no Transformers.js CDN)
    for fname in ("index.html", "ai-demo.js", "ai-worker.js"):
        txt = (ai_dir / fname).read_text(encoding="utf-8")
        for forbidden in ("@huggingface/transformers", "cdn.jsdelivr.net", "onnxruntime"):
            assert forbidden not in txt, f"Forbidden external ML runtime `{forbidden}` found in site/ai-demo/{fname}"

    ai_html = (ai_dir / "index.html").read_text(encoding="utf-8")
    ai_js = (ai_dir / "ai-demo.js").read_text(encoding="utf-8")
    ai_worker = (ai_dir / "ai-worker.js").read_text(encoding="utf-8")

    # Thin-host invariants: active compiler-emitted WebGPU slab/plan/batch API, in-Wasm CpuModel, KV prefix reuse
    for required_sym in (
        "createUniformSlab(",
        "bakePlan(",
        "beginBatch()",
        "runPlan(",
        "boxHandle(",
        "cpu_model_forward_token(",
        "reusedPrefixTokens",
    ):
        assert required_sym in ai_worker, f"site/ai-demo/ai-worker.js missing thin-host symbol `{required_sym}`"
    for forbidden_hack in ("taut_wasm_text_ptr", "writeParamSlot"):
        assert forbidden_hack not in ai_worker, f"Forbidden low-level hack `{forbidden_hack}` found in site/ai-demo/ai-worker.js"

    # Every $('...') / getElementById('...') in ai-demo.js must exist in index.html
    js_ids = set(re.findall(r"(?:\$|getElementById)\(\s*['\"]([A-Za-z0-9_-]+)['\"]\s*\)", ai_js))
    html_ids = set(re.findall(r'\bid="([^"]+)"', ai_html))
    missing_ids = sorted(js_ids - html_ids)
    assert not missing_ids, f"ai-demo.js references missing HTML IDs: {missing_ids}"

    # Every <option value="..."> inside ai-model-select must exist in both ai-demo.js and ai-worker.js
    sel_m = re.search(r'<select id="ai-model-select"[^>]*>(.*?)</select>', ai_html, re.S)
    assert sel_m, "Missing #ai-model-select in site/ai-demo/index.html"
    opt_keys = re.findall(r'<option value="([^"]+)"', sel_m.group(1))
    assert len(opt_keys) >= 3, f"Expected >= 3 GGUF models in ai-model-select, got {opt_keys}"
    for k in opt_keys:
        assert f"'{k}':" in ai_js or f'"{k}":' in ai_js, f"Model key `{k}` missing from ai-demo.js"
        assert f"'{k}':" in ai_worker or f'"{k}":' in ai_worker, f"Model key `{k}` missing from ai-worker.js"

    # Verify bilingual quick prompt chips exist (Chinese + English)
    prompts = re.findall(r'data-prompt="([^"]+)"', ai_html)
    assert len(prompts) >= 4, f"Expected >= 4 quick prompt chips, found {len(prompts)}"
    joined = "\n".join(prompts)
    assert re.search(r"[\u4e00-\u9fff]", joined), "Expected Chinese prompt chip in ai-demo"

    # Syntax-check all JS/MJS modules
    for mod in ("ai-demo.js", "ai-worker.js", "taut_ai_engine.mjs", "taut_ai_gpu.mjs"):
        subprocess.run(["node", "--check", f"site/ai-demo/{mod}"], cwd=ROOT, check=True)

    # Verify pure-Taut browser AI sources pass `taut check`
    for src_path in ("examples/browser_ai/taut_wasm_engine.taut", "examples/browser_ai/taut_llm_kernels.taut"):
        subprocess.run([str(TAUT_BIN), "check", src_path], cwd=ROOT, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    # End-to-end V8 Wasm32 SIMD runtime test: synthetic GGUF v3 -> BPE -> CPU kernels -> liveObjects === 0
    subprocess.run(
        [
            "node",
            "--input-type=module",
            "-e",
            """
import fs from "node:fs";
import { loadTautWasm } from "./site/ai-demo/taut_ai_engine.mjs";

const wasmBytes = fs.readFileSync("site/ai-demo/taut_ai_engine.wasm");
const eng = await loadTautWasm(wasmBytes);
const metaInfo = JSON.parse(fs.readFileSync("site/ai-demo/taut_meta.json", "utf8"));
if (metaInfo.kernel_count !== 12 || metaInfo.total_proofs < 80) {
  throw new Error("Unexpected taut_meta.json stats: " + JSON.stringify(metaInfo));
}

// Build a minimal valid GGUF v3 binary with GPT-2 byte-level BPE tokens & 1 Q4_0 tensor
const parts = [];
const enc = new TextEncoder();
const pushU32 = (v) => { const b = new ArrayBuffer(4); new DataView(b).setUint32(0, v, true); parts.push(new Uint8Array(b)); };
const pushU64 = (v) => { const b = new ArrayBuffer(8); new DataView(b).setBigUint64(0, BigInt(v), true); parts.push(new Uint8Array(b)); };
const pushF32 = (v) => { const b = new ArrayBuffer(4); new DataView(b).setFloat32(0, v, true); parts.push(new Uint8Array(b)); };
const pushStr = (s) => { const u = enc.encode(s); pushU64(u.length); parts.push(u); };
const pushKV = (k, ty, fn) => { pushStr(k); pushU32(ty); fn(); };

// GPT-2 byte -> unicode mapping for all 256 bytes
function gpt2Cp(b) {
  if ((b >= 33 && b <= 126) || (b >= 161 && b <= 172) || (b >= 174 && b <= 255)) return b;
  let n = 0;
  for (let i = 0; i < b; i++) {
    if (!((i >= 33 && i <= 126) || (i >= 161 && i <= 172) || (i >= 174 && i <= 255))) n++;
  }
  return 256 + n;
}
const vocab = [];
for (let b = 0; b < 256; b++) vocab.push(String.fromCodePoint(gpt2Cp(b)));
vocab.push("<|im_start|>", "<|im_end|>", "Hi");

parts.push(enc.encode("GGUF"));
pushU32(3); // version 3
pushU64(1); // 1 tensor
pushU64(11); // 11 KV pairs
pushKV("general.architecture", 8, () => pushStr("qwen2"));
pushKV("qwen2.block_count", 4, () => pushU32(2));
pushKV("qwen2.embedding_length", 4, () => pushU32(64));
pushKV("qwen2.feed_forward_length", 4, () => pushU32(128));
pushKV("qwen2.attention.head_count", 4, () => pushU32(2));
pushKV("qwen2.attention.head_count_kv", 4, () => pushU32(1));
pushKV("qwen2.rope.freq_base", 6, () => pushF32(1000000.0));
pushKV("qwen2.attention.layer_norm_rms_epsilon", 6, () => pushF32(1e-6));
pushKV("tokenizer.ggml.eos_token_id", 4, () => pushU32(257));
pushKV("tokenizer.ggml.tokens", 9, () => { pushU32(8); pushU64(vocab.length); for (const t of vocab) pushStr(t); });
pushKV("tokenizer.ggml.merges", 9, () => { pushU32(8); pushU64(1); pushStr("H i"); });
// 1 tensor: [32, 2] Q4_0
pushStr("blk.0.attn_q.weight"); pushU32(2); pushU64(32); pushU64(2); pushU32(2); pushU64(0);
const totalLen = parts.reduce((a, p) => a + p.length, 0);
const hdr = new Uint8Array(totalLen + 64);
let off = 0;
for (const p of parts) { hdr.set(p, off); off += p.length; }

const parsed = JSON.parse(eng.parse_gguf_header_json(hdr));
if (!parsed.ok || parsed.arch !== "qwen2" || parsed.n_layers !== 2 || parsed.tensors.length !== 1) {
  throw new Error("GGUF parse mismatch: " + JSON.stringify(parsed));
}
const tok = eng.bpe_load(hdr);
if (eng.liveObjects() > 15) {
  throw new Error("Expected flat-pool BPE liveObjects <= 15, got " + eng.liveObjects());
}
const ids = eng.bpe_encode(tok, "<|im_start|>Hi中文<|im_end|>");
if (!(ids instanceof Int32Array) || ids[0] !== 256 || ids[1] !== 258 || ids[ids.length - 1] !== 257) {
  throw new Error("Unexpected BPE Int32Array ids: " + JSON.stringify(Array.from(ids || [])));
}
const dec = new TextDecoder("utf-8", { fatal: true });
let rt = "";
for (const id of ids) rt += dec.decode(eng.bpe_decode_token(tok, id), { stream: true });
rt += dec.decode();
if (rt !== "Hi中文") throw new Error("UTF-8 BPE round-trip mismatch: " + JSON.stringify(rt));
eng.freeHandle(tok);

// Exercise full in-Wasm CpuModel (`@derive(Default)` + `inout` `boxHandle` KV cache)
const f32Bits = (v) => { const b = new ArrayBuffer(4); new Float32Array(b)[0] = v; return new Uint32Array(b)[0]; };
const mBox = eng.boxHandle(eng.cpu_model_create(1, 32, 32, 2, 1, 16, 4, 16, 1, f32Bits(1e-6), f32Bits(10000.0)));
const mkQ4 = (r, c) => new Uint8Array(r * (c / 32) * 18).fill(0x3C);
const mkNorm = (n) => new Uint8Array(new Float32Array(n).fill(1.0).buffer);
eng.cpu_model_set_global(mBox, 0, mkQ4(4, 32), 2);
eng.cpu_model_set_global(mBox, 1, mkNorm(32), 0);
for (const [s, d, ty] of [[0, mkNorm(32), 0], [1, mkQ4(32, 32), 2], [2, mkQ4(16, 32), 2], [3, mkQ4(16, 32), 2], [4, mkQ4(32, 32), 2], [5, mkNorm(32), 0], [6, mkQ4(32, 32), 2], [7, mkQ4(32, 32), 2], [8, mkQ4(32, 32), 2]]) {
  eng.cpu_model_set_layer(mBox, 0, s, d, ty);
}
const cpuLive0 = eng.liveObjects();
const t0 = eng.cpu_model_forward_token(mBox, 0, 0, 0, 0, 1, 1000, 1);
const t1 = eng.cpu_model_forward_token(mBox, 1, 1, 1, 0, 1, 1000, 2);
if (t0 !== -1 || t1 < 0 || t1 >= 4 || eng.liveObjects() !== cpuLive0) {
  throw new Error(`CpuModel forward failed: t0=${t0} t1=${t1} live=${eng.liveObjects()} vs ${cpuLive0}`);
}
eng.freeHandle(mBox);

// Exercise Wasm32 SIMD compute kernels + sampling
const q4 = new Uint8Array(18);
q4[0] = 0x00; q4[1] = 0x3C; // f16 1.0
for (let i = 0; i < 16; i++) q4[2 + i] = 0x99; // (9-8)=1 for all 32 nibbles
const x32 = new Float32Array(32).fill(1.0);
const g = eng.cpu_q4_0_gemv(q4, x32, 1, 32);
if (Math.abs(g[0] - 32.0) > 1e-3) throw new Error("cpu_q4_0_gemv expected 32, got " + g[0]);

const normW = new Uint8Array(new Float32Array(32).fill(1.0).buffer);
const rn = eng.cpu_rmsnorm(x32, normW, 32, 1e-6);
if (Math.abs(rn[0] - 1.0) > 1e-3) throw new Error("cpu_rmsnorm expected 1.0, got " + rn[0]);

const swi = eng.cpu_swiglu(new Float32Array([0.0, 2.0]), new Float32Array([3.0, 1.0]), 2);
if (Math.abs(swi[0]) > 1e-4 || Math.abs(swi[1] - 2.0 / (1 + Math.exp(-2))) > 1e-3) {
  throw new Error("cpu_swiglu mismatch: " + JSON.stringify([...swi]));
}
const best = eng.sample_next_token(new Float32Array([0.1, 4.2, -1.0, 2.0]), 4, 0, 1, 1000, 7);
if (best !== 1) throw new Error("sample_next_token expected 1, got " + best);

if (eng.liveObjects() !== 0) {
  throw new Error("Perceus RC leak detected: liveObjects=" + eng.liveObjects());
}
console.log(`  [OK] Taut AI Demo verified (${wasmBytes.length}B .wasm, 12 WGSL kernels, ${metaInfo.total_proofs} proofs, GGUF+BPE+Wasm SIMD+Perceus liveObjects=0)`);
""",
        ],
        cwd=ROOT,
        check=True,
    )


def verify_static_hygiene() -> None:
    print("6. Running permanent static hygiene audit (`scripts/audit_hygiene.py`)...")
    subprocess.run([sys.executable, str(ROOT / "scripts/audit_hygiene.py")], cwd=ROOT, check=True)


def main() -> int:
    fast_mode = "--fast" in sys.argv[1:]
    assert TAUT_BIN.is_file(), f"Taut binary not found at {TAUT_BIN}"
    verify_generated_site_in_sync()
    verify_readme_examples()
    verify_website_cookbook_ai_examples()
    verify_site_links_and_js()
    if fast_mode:
        print("4-5. [--fast] Skipping Playground & Browser AI Demo WASM rebuilds (covered on site/apps/wasm PRs, main & nightly).")
    else:
        verify_playground_wasm()
        verify_browser_ai_demo()
    verify_static_hygiene()
    label = "FAST WEBSITE, HYGIENE & README CHECKS" if fast_mode else "ALL WEBSITE, AI DEMO, PLAYGROUND, HYGIENE & README CHECKS"
    print(f"\n{label} PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
