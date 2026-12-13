#!/usr/bin/env python3
"""abi-cafe-Style Cross-Compiler Randomized C-ABI Layout & Call-Boundary Fuzzer (D-38).

Generates randomized C-ABI boundary suites testing exact layout and calling-convention
agreement between Taut (`@ffi.repr(C)`, `@ffi.packed`, `@ffi.align(N)`, `size_of`,
`align_of`, `offset_of`, `c_fn_ptr`, `c_call_ptr`) and the host C compiler (`clang`/`cc`):

  1. Flat `@ffi.repr(C)` structs mixing all C scalar types (`Int8`, `UInt8`, `Int16`,
     `UInt16`, `Int32`, `UInt32`, `Int64`, `UInt64`, `Float32`, `Float64`, `Bool`).
  2. `@ffi.packed` structs (1-byte packed alignment vs C `__attribute__((packed))` /
     MSVC `#pragma pack(push, 1)`).
  3. `@ffi.align(N)` over-aligned structs (`N in {8, 16, 32}`) vs C `_Alignas(N)`.
  4. Homogeneous Floating-Point Aggregates (HFAs: 2..4 `Float32` / `Float64` fields).
  5. Roundtrip mutation across `Ptr[S]` / `MutPtr[S]` + bidirectional function-pointer
     callbacks (`c_fn_ptr` passed Taut -> C and C function pointer invoked via `c_call_ptr`).
  6. Enforces BOTH LLVM AOT `-O2` (against live host C) AND Cranelift JIT layout +
     `c_call_ptr` parity with `live_objects == 0` on every seed.

Usage:
  python3 scripts/fuzz_c_abi_cafe.py [--seeds 16] [--seed-start 0] [--taut-bin PATH]
"""
from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class FieldType:
    taut_ty: str
    c_ty: str
    kind: str  # "s", "u", "f32", "f64", "bool"
    bits: int


SCALAR_TYPES: list[FieldType] = [
    FieldType("Int8", "int8_t", "s", 8),
    FieldType("UInt8", "uint8_t", "u", 8),
    FieldType("Int16", "int16_t", "s", 16),
    FieldType("UInt16", "uint16_t", "u", 16),
    FieldType("Int32", "int32_t", "s", 32),
    FieldType("UInt32", "uint32_t", "u", 32),
    FieldType("Int64", "int64_t", "s", 64),
    FieldType("UInt64", "uint64_t", "u", 64),
    FieldType("Float32", "float", "f32", 32),
    FieldType("Float64", "double", "f64", 64),
    FieldType("Bool", "bool", "bool", 8),
]


@dataclass
class StructSpec:
    name: str
    attr: str  # "repr_c", "packed", "align_8", "align_16", "align_32"
    fields: list[tuple[str, FieldType, int]]  # (field_name, type, seed_val)


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    exe = "taut.exe" if os.name == "nt" else "taut"
    if os.environ.get("CARGO_TARGET_DIR"):
        td = Path(os.environ["CARGO_TARGET_DIR"])
        for prof in ("release", "debug"):
            cand = td / prof / exe
            if cand.is_file():
                return cand
    for prof in ("release", "debug"):
        cand = ROOT / "target" / prof / exe
        if cand.is_file():
            return cand
    return Path("taut")


def gen_val_for(rng: random.Random, ft: FieldType) -> int:
    if ft.kind == "bool":
        return rng.randint(0, 1)
    if ft.kind == "f32" or ft.kind == "f64":
        # Exact binary-representable small integers/halves so C & Taut compare bit-identically.
        return rng.randint(-50, 50)
    if ft.kind == "s":
        if ft.bits == 8:
            return rng.randint(-60, 60)
        if ft.bits == 16:
            return rng.randint(-1200, 1200)
        return rng.randint(-50000, 50000)
    if ft.bits == 8:
        return rng.randint(1, 120)
    if ft.bits == 16:
        return rng.randint(1, 3000)
    return rng.randint(1, 90000)


def taut_lit(ft: FieldType, val: int) -> str:
    if ft.kind == "bool":
        return "true" if val != 0 else "false"
    if ft.kind == "f32":
        return f"({val}.5 as Float32)"
    if ft.kind == "f64":
        return f"{val}.25"
    if ft.taut_ty in ("Int8", "UInt8", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64"):
        return f"({val} as {ft.taut_ty})"
    return str(val)


def c_lit(ft: FieldType, val: int) -> str:
    if ft.kind == "bool":
        return "true" if val != 0 else "false"
    if ft.kind == "f32":
        return f"{val}.5f"
    if ft.kind == "f64":
        return f"{val}.25"
    if ft.kind == "u":
        return f"({ft.c_ty}){val}ULL"
    return f"({ft.c_ty}){val}LL"


def c_mutated_lit(ft: FieldType, val: int) -> str:
    if ft.kind == "bool":
        return "false" if val != 0 else "true"
    if ft.kind == "f32":
        return f"{val + 3}.5f"
    if ft.kind == "f64":
        return f"{val + 5}.25"
    if ft.kind == "u":
        return f"({ft.c_ty}){val + 7}ULL"
    return f"({ft.c_ty}){val + 11}LL"


def taut_mutated_lit(ft: FieldType, val: int) -> str:
    if ft.kind == "bool":
        return "false" if val != 0 else "true"
    if ft.kind == "f32":
        return f"({val + 3}.5 as Float32)"
    if ft.kind == "f64":
        return f"{val + 5}.25"
    if ft.kind == "u":
        return f"({val + 7} as {ft.taut_ty})"
    return f"({val + 11} as {ft.taut_ty})"


def gen_structs(seed: int) -> list[StructSpec]:
    rng = random.Random(seed * 2654435761 + 17)
    specs: list[StructSpec] = []

    # 1. Mixed @ffi.repr(C) struct with 3..7 random scalar fields
    n1 = rng.randint(3, 7)
    f1 = [(f"f{i}", rng.choice(SCALAR_TYPES), 0) for i in range(n1)]
    f1 = [(nm, ft, gen_val_for(rng, ft)) for nm, ft, _ in f1]
    specs.append(StructSpec(f"CRepr_{seed}", "repr_c", f1))

    # 2. @ffi.packed struct with 3..6 unaligned scalar fields
    n2 = rng.randint(3, 6)
    packed_pool = [t for t in SCALAR_TYPES if t.kind in ("s", "u", "bool")]
    f2 = [(f"p{i}", rng.choice(packed_pool), 0) for i in range(n2)]
    f2 = [(nm, ft, gen_val_for(rng, ft)) for nm, ft, _ in f2]
    specs.append(StructSpec(f"CPacked_{seed}", "packed", f2))

    # 3. @ffi.align(N) over-aligned struct
    align_n = rng.choice([8, 16, 32])
    n3 = rng.randint(2, 5)
    f3 = [(f"a{i}", rng.choice(SCALAR_TYPES), 0) for i in range(n3)]
    f3 = [(nm, ft, gen_val_for(rng, ft)) for nm, ft, _ in f3]
    specs.append(StructSpec(f"CAlign_{seed}", f"align_{align_n}", f3))

    # 4. HFA (Homogeneous Floating-Point Aggregate: 2..4 Float32 or Float64 fields)
    hfa_ty = rng.choice([SCALAR_TYPES[8], SCALAR_TYPES[9]])
    n4 = rng.randint(2, 4)
    f4 = [(f"h{i}", hfa_ty, gen_val_for(rng, hfa_ty)) for i in range(n4)]
    specs.append(StructSpec(f"CHfa_{seed}", "repr_c", f4))

    return specs


def emit_c_file(seed: int, specs: list[StructSpec]) -> str:
    lines = [
        "#include <stdbool.h>",
        "#include <stddef.h>",
        "#include <stdint.h>",
        "",
        "#if defined(_MSC_VER)",
        "#define TAUT_PACK_START __pragma(pack(push, 1))",
        "#define TAUT_PACK_END   __pragma(pack(pop))",
        "#define TAUT_PACK_ATTR",
        "#define TAUT_ALIGN_PRE(n) __declspec(align(n))",
        "#define TAUT_ALIGN_POST(n)",
        "#define TAUT_ALIGNOF(t) ((int64_t)__alignof(t))",
        "#else",
        "#define TAUT_PACK_START",
        "#define TAUT_PACK_END",
        "#define TAUT_PACK_ATTR __attribute__((packed))",
        "#define TAUT_ALIGN_PRE(n)",
        "#define TAUT_ALIGN_POST(n) __attribute__((aligned(n)))",
        "#define TAUT_ALIGNOF(t) ((int64_t)_Alignof(t))",
        "#endif",
        "",
    ]

    for sp in specs:
        if sp.attr == "packed":
            lines.append("TAUT_PACK_START")
            lines.append(f"typedef struct TAUT_PACK_ATTR {sp.name} {{")
            for nm, ft, _ in sp.fields:
                lines.append(f"    {ft.c_ty} {nm};")
            lines.append(f"}} {sp.name};")
            lines.append("TAUT_PACK_END")
        elif sp.attr.startswith("align_"):
            al = int(sp.attr.split("_")[1])
            lines.append(f"typedef struct TAUT_ALIGN_PRE({al}) {sp.name} {{")
            for nm, ft, _ in sp.fields:
                lines.append(f"    {ft.c_ty} {nm};")
            lines.append(f"}} TAUT_ALIGN_POST({al}) {sp.name};")
        else:
            lines.append(f"typedef struct {sp.name} {{")
            for nm, ft, _ in sp.fields:
                lines.append(f"    {ft.c_ty} {nm};")
            lines.append(f"}} {sp.name};")
        lines.append("")

        # Layout & roundtrip verification helper in C
        off_params = ", ".join(f"int64_t o_{nm}" for nm, _, _ in sp.fields)
        lines.append(
            f"int64_t c_check_{sp.name}({sp.name}* s, int64_t t_sz, int64_t t_al, {off_params}) {{"
        )
        lines.append(f"    if (t_sz != (int64_t)sizeof({sp.name})) return -1000 - (int64_t)sizeof({sp.name});")
        lines.append(f"    if (t_al != TAUT_ALIGNOF({sp.name})) return -2000 - TAUT_ALIGNOF({sp.name});")
        lines.append(f"    if (((uintptr_t)s & ((uintptr_t)TAUT_ALIGNOF({sp.name}) - 1u)) != 0u) return -5000;")
        for idx, (nm, ft, val) in enumerate(sp.fields):
            lines.append(f"    if (o_{nm} != (int64_t)offsetof({sp.name}, {nm})) return -{3000 + idx};")
            lines.append(f"    if (s->{nm} != {c_lit(ft, val)}) return -{4000 + idx};")
        for nm, ft, val in sp.fields:
            lines.append(f"    s->{nm} = {c_mutated_lit(ft, val)};")
        lines.append("    return 1;")
        lines.append("}")
        lines.append("")

    # Bidirectional callback + C function pointer return
    k_mul = (seed % 7) + 2
    k_add = (seed % 13) + 5
    lines.extend([
        f"static int64_t c_leaf_fn_{seed}(int64_t a, int64_t b) {{ return a * {k_mul} + b + {k_add}; }}",
        f"int64_t c_get_leaf_ptr_{seed}(void) {{ return (int64_t)(uintptr_t)&c_leaf_fn_{seed}; }}",
        f"int64_t c_invoke_taut_cb_{seed}(int64_t cb_addr, int64_t x, int64_t y) {{",
        "    int64_t (*fn)(int64_t, int64_t) = (int64_t (*)(int64_t, int64_t))(uintptr_t)cb_addr;",
        "    return fn(x, y);",
        "}",
        "",
    ])
    return "\n".join(lines)


def emit_taut_aot_file(seed: int, specs: list[StructSpec]) -> str:
    k_mul = (seed % 7) + 2
    k_add = (seed % 13) + 5
    lines = ["import std.ffi", ""]
    for sp in specs:
        if sp.attr == "packed":
            lines.append("@ffi.packed")
        elif sp.attr.startswith("align_"):
            al = int(sp.attr.split("_")[1])
            lines.append("@ffi.repr(C)")
            lines.append(f"@ffi.align({al})")
        else:
            lines.append("@ffi.repr(C)")
        lines.append(f"pub record {sp.name} {{")
        for nm, ft, _ in sp.fields:
            lines.append(f"    {nm} {ft.taut_ty}")
        lines.append("}")
        lines.append("")

    lines.append('extern "C" {')
    for sp in specs:
        off_params = ", ".join(f"o_{nm} Int64" for nm, _, _ in sp.fields)
        lines.append(
            f"    fn c_check_{sp.name}(s MutPtr[{sp.name}], t_sz Int64, t_al Int64, {off_params}) Int64"
        )
    lines.append(f"    fn c_get_leaf_ptr_{seed}() Int64")
    lines.append(f"    fn c_invoke_taut_cb_{seed}(cb Int64, x Int64, y Int64) Int64")
    lines.append("}")
    lines.append("")

    lines.extend([
        f"fn taut_cb_{seed}(a Int, b Int) Int {{",
        f"    a * {k_mul + 1} - b + {k_add}",
        "}",
        "",
        "pub fn main() Int {",
        "    var passed = 0",
    ])

    for sp in specs:
        inits = ", ".join(f"{nm} = {taut_lit(ft, val)}" for nm, ft, val in sp.fields)
        offs = ", ".join(f'offset_of({sp.name}, "{nm}") as Int64' for nm, _, _ in sp.fields)
        vname = f"s_{sp.name.lower()}"
        lines.append(f"    var {vname} = {sp.name} {{ {inits} }}")
        lines.append(
            f"    let rc_{sp.name.lower()} = unsafe {{ c_check_{sp.name}(MutPtr.of({vname}), size_of[{sp.name}]() as Int64, align_of[{sp.name}]() as Int64, {offs}) }}"
        )
        lines.append(f"    assert (rc_{sp.name.lower()} as Int) == 1")
        for nm, ft, val in sp.fields:
            lines.append(f"    assert {vname}.{nm} == {taut_mutated_lit(ft, val)}")
        lines.append("    passed += 1")

    x_val = 19 + (seed % 11)
    y_val = 7 + (seed % 5)
    exp_c = x_val * k_mul + y_val + k_add
    exp_t = x_val * (k_mul + 1) - y_val + k_add
    lines.extend([
        f"    let c_fp = unsafe {{ c_get_leaf_ptr_{seed}() as Int }}",
        f"    let r_c = unsafe {{ c_call_ptr(c_fp, {x_val}, {y_val}) }}",
        f"    assert r_c == {exp_c}",
        f"    let r_t = unsafe {{ c_invoke_taut_cb_{seed}(c_fn_ptr(taut_cb_{seed}) as Int64, {x_val} as Int64, {y_val} as Int64) as Int }}",
        f"    assert r_t == {exp_t}",
        f"    assert passed == {len(specs)}",
        "    passed",
        "}",
        "",
    ])
    return "\n".join(lines)


def emit_taut_jit_parity_file(seed: int, specs: list[StructSpec]) -> str:
    """Standalone Taut test checking JIT vs AOT parity on layout intrinsics + c_call_ptr."""
    lines = ["import std.ffi", ""]
    for sp in specs:
        if sp.attr == "packed":
            lines.append("@ffi.packed")
        elif sp.attr.startswith("align_"):
            al = int(sp.attr.split("_")[1])
            lines.append("@ffi.repr(C)")
            lines.append(f"@ffi.align({al})")
        else:
            lines.append("@ffi.repr(C)")
        lines.append(f"pub record {sp.name} {{")
        for nm, ft, _ in sp.fields:
            lines.append(f"    {nm} {ft.taut_ty}")
        lines.append("}")
        lines.append("")

    for sp in specs:
        inits = ", ".join(f"{nm} = {taut_lit(ft, val)}" for nm, ft, val in sp.fields)
        lines.append(f"fn mk_{sp.name.lower()}() {sp.name} {{ {sp.name} {{ {inits} }} }}")
    lines.extend([
        "",
        f"fn cb_{seed}(a Int, b Int) Int {{ a * 3 + b * 5 + {seed} }}",
        "pub fn main() Int {",
        "    var acc = 0",
    ])
    for sp in specs:
        inits = ", ".join(f"{nm} = {taut_lit(ft, val)}" for nm, ft, val in sp.fields)
        vname = f"j_{sp.name.lower()}"
        hname = f"h_{sp.name.lower()}"
        lines.append(f"    let {vname} = {sp.name} {{ {inits} }}")
        lines.append(f"    let {hname} = mk_{sp.name.lower()}()")
        lines.append(f"    let al_{sp.name.lower()} = align_of[{sp.name}]() as Int")
        lines.append(f"    assert ((unsafe {{ Ptr.of({vname}) as Int }}) & (al_{sp.name.lower()} - 1)) == 0")
        lines.append(f"    assert ((unsafe {{ Ptr.of({hname}) as Int }}) & (al_{sp.name.lower()} - 1)) == 0")
        lines.append(f"    acc += (size_of[{sp.name}]() as Int) + al_{sp.name.lower()}")
        for nm, ft, val in sp.fields:
            lines.append(f'    acc += offset_of({sp.name}, "{nm}") as Int')
            lines.append(f"    assert {vname}.{nm} == {taut_lit(ft, val)}")
            lines.append(f"    assert {hname}.{nm} == {taut_lit(ft, val)}")
    lines.extend([
        f"    let fp = c_fn_ptr(cb_{seed})",
        f"    acc += unsafe {{ c_call_ptr(fp, 11, 13) }}",
        "    acc",
        "}",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description="abi-cafe-style randomized C-ABI fuzzer")
    ap.add_argument("--seeds", type=int, default=16)
    ap.add_argument("--seed-start", type=int, default=0)
    ap.add_argument("--taut-bin", default=None)
    args = ap.parse_args()

    taut = find_taut_bin(args.taut_bin)
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    total_structs = 0
    total_fields = 0
    with tempfile.TemporaryDirectory(prefix="taut_abi_cafe_") as td_str:
        td = Path(td_str)
        for seed in range(args.seed_start, args.seed_start + args.seeds):
            specs = gen_structs(seed)
            total_structs += len(specs)
            total_fields += sum(len(sp.fields) for sp in specs)

            c_path = td / f"abi_{seed}.c"
            t_path = td / f"abi_{seed}.taut"
            bin_path = td / (f"abi_{seed}.exe" if os.name == "nt" else f"abi_{seed}")
            c_path.write_text(emit_c_file(seed, specs), encoding="utf-8")
            t_path.write_text(emit_taut_aot_file(seed, specs), encoding="utf-8")

            # 1. Build & run LLVM AOT -O2 linked against live host C compiler
            bld = subprocess.run(
                [
                    str(taut), "build", str(t_path),
                    "--opt", "O2",
                    "--c-src", str(c_path),
                    "-o", str(bin_path),
                ],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=120,
            )
            if bld.returncode != 0:
                print(f"FAIL seed={seed} AOT build:\n{bld.stdout}\n{bld.stderr}", file=sys.stderr)
                return 1
            run = subprocess.run([str(bin_path)], capture_output=True, text=True, timeout=30)
            if run.returncode != 0 or f"main() => {len(specs)}" not in run.stdout:
                print(f"FAIL seed={seed} AOT run (rc={run.returncode}):\n{run.stdout}\n{run.stderr}", file=sys.stderr)
                return 1
            if "live_objects=" in run.stdout and "live_objects=0" not in run.stdout:
                print(f"FAIL seed={seed} AOT leak:\n{run.stdout}", file=sys.stderr)
                return 1

            # 2. Verify Cranelift JIT <-> LLVM AOT parity on layout intrinsics + c_call_ptr
            jp_path = td / f"jit_parity_{seed}.taut"
            jp_path.write_text(emit_taut_jit_parity_file(seed, specs), encoding="utf-8")
            r_jit = subprocess.run(
                [str(taut), "run", "--backend", "jit", str(jp_path)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60,
            )
            r_aot = subprocess.run(
                [str(taut), "run", "--backend", "aot", str(jp_path)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60,
            )
            if r_jit.returncode != 0 or r_aot.returncode != 0:
                print(
                    f"FAIL seed={seed} JIT/AOT parity run:\nJIT({r_jit.returncode}): {r_jit.stdout}{r_jit.stderr}\nAOT({r_aot.returncode}): {r_aot.stdout}{r_aot.stderr}",
                    file=sys.stderr,
                )
                return 1
            jit_ret = [ln for ln in r_jit.stdout.splitlines() if "main() =>" in ln]
            aot_ret = [ln for ln in r_aot.stdout.splitlines() if "main() =>" in ln]
            if not jit_ret or jit_ret != aot_ret:
                print(f"FAIL seed={seed} JIT vs AOT divergence: jit={jit_ret} aot={aot_ret}", file=sys.stderr)
                return 1
            if "live_objects=0" not in r_jit.stdout or (
                "live_objects=" in r_aot.stdout and "live_objects=0" not in r_aot.stdout
            ):
                print(f"FAIL seed={seed} JIT/AOT leak:\nJIT: {r_jit.stdout}\nAOT: {r_aot.stdout}", file=sys.stderr)
                return 1

    print(
        f"abi-cafe C-ABI Fuzzer PASS: {args.seeds}/{args.seeds} seeds "
        f"({total_structs} C/packed/align/HFA structs, {total_fields} fields, "
        f"host-C roundtrip + bidirectional c_fn_ptr/c_call_ptr + JIT<->AOT parity, 0 divergences, live_objects=0)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
