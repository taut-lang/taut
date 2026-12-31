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
"${TAUT}" build --target wasm32 --opt O2 \
  -o "${OUT_WASM}" \
  "${ENTRY_SRC}"

# Ensure Wasm32 linear memory (Section 5) and downward-growing __stack_pointer (Section 6, global 0)
# comfortably cover all active data segments plus a dedicated 4 MiB stack region before JS heap starts.
python3 - "${OUT_WASM}" <<'PY'
import sys
from pathlib import Path

path = Path(sys.argv[1])
b = path.read_bytes()
assert b[:4] == b"\x00asm", f"invalid wasm magic in {path}"

def read_uleb(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        byte = buf[pos]
        pos += 1
        val |= (byte & 0x7F) << shift
        if (byte & 0x80) == 0:
            return val, pos
        shift += 7

def encode_uleb(val: int) -> bytes:
    out = bytearray()
    while True:
        lo = val & 0x7F
        val >>= 7
        if val == 0:
            out.append(lo)
            return bytes(out)
        out.append(lo | 0x80)

def encode_sleb(val: int) -> bytes:
    out = bytearray()
    while True:
        byte = val & 0x7F
        val >>= 7
        done = (val == 0 and (byte & 0x40) == 0) or (val == -1 and (byte & 0x40) != 0)
        if done:
            out.append(byte)
            return bytes(out)
        out.append(byte | 0x80)

# Pass 1: find highest end address across active data segments (Section 11)
pos = 8
max_data_end = 0
sections: list[tuple[int, bytes]] = []
while pos < len(b):
    sid = b[pos]
    pos += 1
    slen, pos = read_uleb(b, pos)
    sec = b[pos : pos + slen]
    pos += slen
    sections.append((sid, sec))
    if sid == 11:
        cnt, p = read_uleb(sec, 0)
        for _ in range(cnt):
            flags, p = read_uleb(sec, p)
            if flags == 0 and sec[p] == 0x41:
                p += 1
                off, p = read_uleb(sec, p)
                assert sec[p] == 0x0B
                p += 1
                dlen, p = read_uleb(sec, p)
                p += dlen
                if off + dlen > max_data_end:
                    max_data_end = off + dlen

# Reserve static data [0..data_aligned] + 4 MiB stack [data_aligned..stack_top] in initial memory.
data_aligned = ((max_data_end + 65535) // 65536) * 65536
stack_top = max(4 * 1024 * 1024, data_aligned + 4 * 1024 * 1024)
init_pages = max(128, (stack_top + 4 * 1024 * 1024 + 65535) // 65536)

out = bytearray(b[:8])
for sid, sec in sections:
    if sid == 5 and len(sec) >= 3 and sec[0] == 1 and sec[1] == 0:
        cur_pages, _ = read_uleb(sec, 2)
        if cur_pages < init_pages:
            sec = bytes([1, 0]) + encode_uleb(init_pages)
    elif sid == 6 and len(sec) >= 5 and sec[0] == 1 and sec[1] == 0x7F and sec[2] == 1 and sec[3] == 0x41:
        # Single mutable i32 global 0 (`__stack_pointer`): place cleanly above static data.
        sec = bytes([1, 0x7F, 1, 0x41]) + encode_sleb(stack_top) + bytes([0x0B])
    out.append(sid)
    out.extend(encode_uleb(len(sec)))
    out.extend(sec)

path.write_bytes(out)
print(
    f"Sized Wasm32 memory/stack: data_end={max_data_end}B, "
    f"stack_top={stack_top // 1024}KiB, init_pages={init_pages} ({init_pages * 64 // 1024}MiB)"
)
PY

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
