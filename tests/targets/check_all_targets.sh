#!/usr/bin/env bash
# Cross-architecture object & WebAssembly build matrix covering:
#   x86 (i686), amd64 (x86_64), arm (ARMv7 + Cortex-M0/M4/M7 + RP2040 + STM32F4),
#   arm64 (aarch64), riscv32, riscv64, Espressif ESP32-C3 & ESP32-C6,
#   and WebAssembly wasm32 & wasm64 (Memory64).
set -euo pipefail

# On macOS (including GitHub Actions macos-15 runners), Apple's /usr/bin/clang only
# ships Apple Silicon / x86_64 Mach-O backends. Prefer Homebrew LLVM + lld when
# installed so all 20 cross-architecture & WebAssembly targets work out of the box.
for llvm_bin in /opt/homebrew/opt/lld/bin /opt/homebrew/opt/llvm/bin /usr/local/opt/lld/bin /usr/local/opt/llvm/bin; do
  if [ -d "$llvm_bin" ]; then
    export PATH="$llvm_bin:$PATH"
  fi
done

taut=${TAUT:-./target/release/taut}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

src="tests/targets/wide_branches.taut"

targets=(
  linux-x86
  linux-x86_64
  macos-x86_64
  windows-x86_64
  linux-arm
  linux-arm64
  macos-arm64
  windows-arm64
  linux-riscv64
  cortex-m0
  cortex-m4
  cortex-m7
  rp2040
  stm32f4
  riscv32
  esp32c3
  esp32c6
  wasm32-freestanding
  wasm32-wasi
  wasm64-freestanding
)

echo "=== Verifying cross-architecture object emission across ${#targets[@]} targets ==="
for t in "${targets[@]}"; do
  out="$tmp/$t.o"
  "$taut" build "$src" --lib obj --opt O2 --target "$t" -o "$out" >/dev/null
  test -s "$out"
  info=$(file "$out" 2>/dev/null || echo "ok")
  printf "  [OK] %-20s -> %s\n" "$t" "$info"
done

# Also verify standalone linked `.wasm` binaries for both wasm32 and wasm64 when wasm-ld is present.
if command -v wasm-ld >/dev/null 2>&1; then
  for wt in wasm32-freestanding wasm64-freestanding; do
    wout="$tmp/$wt.wasm"
    "$taut" build "$src" --opt O2 --target "$wt" -o "$wout" >/dev/null
    test -s "$wout"
    # Verify exact WebAssembly binary magic (\0asm)
    python3 -c 'import sys; b = open(sys.argv[1], "rb").read(4); assert b == b"\x00asm", f"bad wasm magic: {b!r}"' "$wout"
    printf "  [OK] %-20s -> linked standalone .wasm (%s bytes)\n" "$wt" "$(wc -c < "$wout" | tr -d ' ')"
  done
fi

echo "ALL ${#targets[@]} CROSS-ARCHITECTURE TARGETS PASSED!"
