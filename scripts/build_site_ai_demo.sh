#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="${ROOT}/site/ai-demo"
SRC_DIR="${OUT_DIR}/sources"
TAUT="${TAUT_BIN:-${ROOT}/target/release/taut}"

if [ ! -x "$TAUT" ]; then
  if command -v taut >/dev/null 2>&1; then
    TAUT="$(command -v taut)"
  else
    echo "Fetching SHA-256-pinned frozen Stage-0 taut seed..."
    python3 "${ROOT}/scripts/fetch_stage0.py" --install-bin "${ROOT}/target/release/taut"
    TAUT="${ROOT}/target/release/taut"
  fi
fi

mkdir -p "$OUT_DIR" "$SRC_DIR"

ENGINE_SRC="${ROOT}/examples/browser_ai/taut_wasm_engine.taut"
KERNEL_SRC="${ROOT}/examples/browser_ai/taut_llm_kernels.taut"
TMP_BIN="$(mktemp "${TMPDIR:-/tmp}/taut_llm_kernels_bin.XXXXXX")"
ENGINE_JSON_FILE="$(mktemp "${TMPDIR:-/tmp}/taut_engine_check.XXXXXX.json")"
KERNEL_JSON_FILE="$(mktemp "${TMPDIR:-/tmp}/taut_kernel_check.XXXXXX.json")"
trap 'rm -f "$TMP_BIN" "$ENGINE_JSON_FILE" "$KERNEL_JSON_FILE"' EXIT

echo "[1/3] Verifying & compiling Pure-Taut Wasm32 SIMD engine..."
"$TAUT" check --json "$ENGINE_SRC" > "$ENGINE_JSON_FILE"
"$TAUT" build --target wasm32 --opt O3 \
  --emit-mjs "${OUT_DIR}/taut_ai_engine.mjs" \
  -o "${OUT_DIR}/taut_ai_engine.wasm" \
  "$ENGINE_SRC"

echo "[2/3] Verifying & compiling Pure-Taut WebGPU WGSL kernels..."
"$TAUT" check --json "$KERNEL_SRC" > "$KERNEL_JSON_FILE"
"$TAUT" build --opt O2 \
  --emit-wgsl "${OUT_DIR}/taut_ai_kernels.wgsl" \
  --emit-webgpu "${OUT_DIR}/taut_ai_gpu.mjs" \
  -o "$TMP_BIN" \
  "$KERNEL_SRC"

echo "[3/3] Copying static .taut sources & generating lightweight site/ai-demo/taut_meta.json..."
cp "$KERNEL_SRC" "${SRC_DIR}/taut_llm_kernels.taut"
cp "$ENGINE_SRC" "${SRC_DIR}/taut_wasm_engine.taut"

python3 - "$ROOT" "$OUT_DIR" "$TAUT" "$ENGINE_JSON_FILE" "$KERNEL_JSON_FILE" <<'PY'
import json, pathlib, subprocess, sys

root = pathlib.Path(sys.argv[1])
out_dir = pathlib.Path(sys.argv[2])
taut_bin = sys.argv[3]
engine_json_path = pathlib.Path(sys.argv[4])
kernel_json_path = pathlib.Path(sys.argv[5])

ver = subprocess.check_output([taut_bin, "--version"], text=True).strip()
eng_check = json.loads(engine_json_path.read_text(encoding="utf-8"))
ker_check = json.loads(kernel_json_path.read_text(encoding="utf-8"))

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
    "source_urls": {
        "kernels_taut": "./sources/taut_llm_kernels.taut",
        "kernels_wgsl": "./taut_ai_kernels.wgsl",
        "engine_taut": "./sources/taut_wasm_engine.taut",
    },
}
meta_path = out_dir / "taut_meta.json"
meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
print(
    f"Built Taut Browser AI Demo ({ver}): "
    f"wasm={wasm_bytes}B, wgsl={meta['wgsl_bytes']}B ({meta['kernel_count']} kernels), "
    f"meta={meta_path.stat().st_size}B, "
    f"proofs={meta['total_proofs']} ({meta['engine_proofs']} engine + {meta['kernel_proofs']} gpu)"
)
PY
