#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="${ROOT}/site/ai-demo"
TAUT="${TAUT_BIN:-${ROOT}/target/release/taut}"

if [ ! -x "$TAUT" ]; then
  echo "Building release taut compiler..."
  (cd "$ROOT" && cargo build --release -p taut-cli)
fi

mkdir -p "$OUT_DIR"

ENGINE_SRC="${ROOT}/examples/browser_ai/taut_wasm_engine.taut"
KERNEL_SRC="${ROOT}/examples/browser_ai/taut_llm_kernels.taut"
TMP_BIN="$(mktemp "${TMPDIR:-/tmp}/taut_llm_kernels_bin.XXXXXX")"
trap 'rm -f "$TMP_BIN"' EXIT

echo "[1/3] Verifying & compiling Pure-Taut Wasm32 SIMD engine..."
ENGINE_CHECK_JSON="$("$TAUT" check --json "$ENGINE_SRC")"
"$TAUT" build --target wasm32 --opt O3 \
  --emit-mjs "${OUT_DIR}/taut_ai_engine.mjs" \
  -o "${OUT_DIR}/taut_ai_engine.wasm" \
  "$ENGINE_SRC"

echo "[2/3] Verifying & compiling Pure-Taut WebGPU WGSL kernels..."
KERNEL_CHECK_JSON="$("$TAUT" check --json "$KERNEL_SRC")"
"$TAUT" build --opt O2 \
  --emit-wgsl "${OUT_DIR}/taut_ai_kernels.wgsl" \
  --emit-webgpu "${OUT_DIR}/taut_ai_gpu.mjs" \
  -o "$TMP_BIN" \
  "$KERNEL_SRC"

echo "[3/3] Generating site/ai-demo/taut_meta.json..."
ENGINE_CHECK_JSON="$ENGINE_CHECK_JSON" KERNEL_CHECK_JSON="$KERNEL_CHECK_JSON" \
python3 - "$ROOT" "$OUT_DIR" "$TAUT" <<'PY'
import json, os, pathlib, subprocess, sys

root = pathlib.Path(sys.argv[1])
out_dir = pathlib.Path(sys.argv[2])
taut_bin = sys.argv[3]

ver = subprocess.check_output([taut_bin, "--version"], text=True).strip()
eng_check = json.loads(os.environ["ENGINE_CHECK_JSON"])
ker_check = json.loads(os.environ["KERNEL_CHECK_JSON"])

eng_src = (root / "examples/browser_ai/taut_wasm_engine.taut").read_text(encoding="utf-8")
ker_src = (root / "examples/browser_ai/taut_llm_kernels.taut").read_text(encoding="utf-8")
wgsl_src = (out_dir / "taut_ai_kernels.wgsl").read_text(encoding="utf-8")
wasm_bytes = (out_dir / "taut_ai_engine.wasm").stat().st_size
mjs_bytes = (out_dir / "taut_ai_engine.mjs").stat().st_size
gpu_mjs_bytes = (out_dir / "taut_ai_gpu.mjs").stat().st_size

def proof_count(rep):
    return len(rep.get("proofs", []))

meta = {
    "compiler_version": ver,
    "wasm_bytes": wasm_bytes,
    "wasm_mjs_bytes": mjs_bytes,
    "wgsl_bytes": len(wgsl_src.encode("utf-8")),
    "webgpu_mjs_bytes": gpu_mjs_bytes,
    "engine_loc": len(eng_src.splitlines()),
    "kernel_loc": len(ker_src.splitlines()),
    "wgsl_loc": len(wgsl_src.splitlines()),
    "kernel_count": wgsl_src.count("@compute "),
    "engine_proofs": proof_count(eng_check),
    "kernel_proofs": proof_count(ker_check),
    "total_proofs": proof_count(eng_check) + proof_count(ker_check),
    "sources": {
        "kernels_taut": ker_src,
        "kernels_wgsl": wgsl_src,
        "engine_taut": eng_src,
    },
}
(out_dir / "taut_meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
print(
    f"Built Taut Browser AI Demo ({ver}): "
    f"wasm={wasm_bytes}B, wgsl={meta['wgsl_bytes']}B ({meta['kernel_count']} kernels), "
    f"proofs={meta['total_proofs']} ({meta['engine_proofs']} engine + {meta['kernel_proofs']} gpu)"
)
PY
