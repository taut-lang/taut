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

# Also verify standalone linked `.wasm` binaries for both wasm32 and wasm64 when wasm-ld is present,
# and execute them live when wasmtime, deno, or node (>= 24) is installed.
if command -v wasm-ld >/dev/null 2>&1; then
  for wt in wasm32-freestanding wasm64-freestanding; do
    wout="$tmp/$wt.wasm"
    "$taut" build "$src" --opt O2 --target "$wt" -o "$wout" >/dev/null
    test -s "$wout"
    # Verify exact WebAssembly binary magic (\0asm)
    python3 -c 'import sys; b = open(sys.argv[1], "rb").read(4); assert b == b"\x00asm", f"bad wasm magic: {b!r}"' "$wout"
    printf "  [OK] %-20s -> linked standalone .wasm (%s bytes)\n" "$wt" "$(wc -c < "$wout" | tr -d ' ')"
  done

  if command -v wasmtime >/dev/null 2>&1; then
    r32=$(wasmtime --invoke taut_fn_main "$tmp/wasm32-freestanding.wasm" 2>/dev/null | tail -n 1 | tr -d '[:space:]')
    test "$r32" = "0"
    r64=$(wasmtime --wasm memory64 --invoke taut_fn_main "$tmp/wasm64-freestanding.wasm" 2>/dev/null | tail -n 1 | tr -d '[:space:]')
    test "$r64" = "0"
    printf "  [OK] %-20s -> executed live via wasmtime (wasm32=%s, wasm64/memory64=%s)\n" "wasm32+wasm64" "$r32" "$r64"
  fi

  if command -v deno >/dev/null 2>&1; then
    deno eval '
      for (const f of ["wasm32-freestanding.wasm", "wasm64-freestanding.wasm"]) {
        const mod = new WebAssembly.Module(Deno.readFileSync(Deno.args[0] + "/" + f));
        const inst = new WebAssembly.Instance(mod, {});
        const rc = inst.exports.taut_fn_main();
        const wb = inst.exports.taut_fn_wide_branch(68719476736n, 3n);
        if (rc !== 0n || wb !== 68719476740n) {
          throw new Error(`unexpected wasm execution result for ${f}: main=${rc}, wide_branch=${wb}`);
        }
      }
    ' "$tmp"
    printf "  [OK] %-20s -> executed live via deno WebAssembly (wasm32 + wasm64/memory64)\n" "wasm32+wasm64"
  fi
fi

# Verify real 32-bit user-mode execution for linux-x86 (i686) and linux-arm (ARMv7-A) under QEMU when present.
ran_wasm=0
if command -v wasm-ld >/dev/null 2>&1 && (command -v wasmtime >/dev/null 2>&1 || command -v deno >/dev/null 2>&1); then
  ran_wasm=1
fi
ran_x86=0
ran_arm=0
if command -v ld.lld >/dev/null 2>&1 && command -v clang >/dev/null 2>&1; then
  if command -v qemu-i386 >/dev/null 2>&1; then
    cat > "$tmp/start_x86.S" <<'ASM'
.text
.global _start
_start:
    call taut_fn_main
    mov %eax, %ebx
    mov $1, %eax
    int $0x80
ASM
    clang --target=i686-unknown-linux-gnu -c "$tmp/start_x86.S" -o "$tmp/start_x86.o"
    ld.lld -static "$tmp/start_x86.o" "$tmp/linux-x86.o" -o "$tmp/run_x86"
    qemu-i386 "$tmp/run_x86"
    ran_x86=1
    printf "  [OK] %-20s -> executed live via qemu-i386 (exit=0)\n" "linux-x86 (i686)"
  fi

  if command -v qemu-arm >/dev/null 2>&1; then
    cat > "$tmp/start_arm.S" <<'ASM'
.text
.syntax unified
.global _start
_start:
    bl taut_fn_main
    mov r7, #1
    svc #0
ASM
    clang --target=armv7-unknown-linux-gnueabihf -c "$tmp/start_arm.S" -o "$tmp/start_arm.o"
    ld.lld -static "$tmp/start_arm.o" "$tmp/linux-arm.o" -o "$tmp/run_arm"
    qemu-arm "$tmp/run_arm"
    ran_arm=1
    printf "  [OK] %-20s -> executed live via qemu-arm (exit=0)\n" "linux-arm (ARMv7)"
  fi
fi

if [ "${REQUIRE_RUNTIME_EXEC:-0}" = "1" ]; then
  test "$ran_wasm" = "1" || { echo "ERROR: wasm32+wasm64 live execution did not run"; exit 1; }
  test "$ran_x86" = "1" || { echo "ERROR: linux-x86 qemu-i386 live execution did not run"; exit 1; }
  test "$ran_arm" = "1" || { echo "ERROR: linux-arm qemu-arm live execution did not run"; exit 1; }
fi

echo "ALL ${#targets[@]} CROSS-ARCHITECTURE TARGETS PASSED!"
