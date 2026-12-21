#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT_DIR="${ROOT_DIR}/site/playground"
OUT_WASM="${OUT_DIR}/taut_playground.wasm"
ENTRY_SRC="${ROOT_DIR}/packages/taut-compiler/playground/wasm_entry.taut"
TAUT="${TAUT_BIN:-${ROOT_DIR}/target/release/taut}"

cd "${ROOT_DIR}"

if [ ! -x "${TAUT}" ]; then
  if command -v taut >/dev/null 2>&1; then
    TAUT="$(command -v taut)"
  else
    echo "Fetching SHA-256-pinned frozen Stage-0 taut seed..."
    python3 "${ROOT_DIR}/scripts/fetch_stage0.py" --install-bin "${ROOT_DIR}/target/release/taut"
    TAUT="${ROOT_DIR}/target/release/taut"
  fi
fi

mkdir -p "${OUT_DIR}"

echo "Building Pure-Taut Browser Playground Wasm32 (${ENTRY_SRC})..."
"${TAUT}" build --target wasm32 --opt O3 \
  -o "${OUT_WASM}" \
  "${ENTRY_SRC}"

if command -v wasm-opt >/dev/null 2>&1; then
  echo "Optimizing with wasm-opt -Oz..."
  wasm-opt -Oz --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals --enable-simd \
    -o "${OUT_WASM}.opt" "${OUT_WASM}"
  mv "${OUT_WASM}.opt" "${OUT_WASM}"
fi

if command -v wasm-tools >/dev/null 2>&1; then
  wasm-tools validate "${OUT_WASM}"
fi

SIZE_BYTES=$(wc -c < "${OUT_WASM}" | tr -d ' ')
SIZE_KB=$(awk "BEGIN { printf \"%.1f\", ${SIZE_BYTES} / 1024 }")
echo "Built ${OUT_WASM} (${SIZE_KB} KiB) from Pure-Taut ${ENTRY_SRC}"
