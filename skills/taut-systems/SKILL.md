# Taut Systems, Typed FFI & Linear Typestate Skill (`taut-systems`)

Zero-cost systems programming, safe C-ABI FFI, nominal domain types, `@linear` typestates, and memory/borrow contracts in Taut v0.8.0.

## Memory-Representation Safety Ladder (Use Highest Safe Rung)
1. **Safe owned/borrowed views**: `List[T]`, `Bytes`, `Text`, `[T; N]` (stack array), `Span[T]` / `MutSpan[T]` (`std.mem`), lexical FFI callbacks (`std.ffi.with_bytes_slice`, `with_text_cstr`, rejecting pointer escape with `E0808`).
2. **Typed pointers**: `Ptr[T]` / `MutPtr[T]` for known C layouts (`Ptr[CTimeSpec]`, `MutPtr[UInt8]` strictly for byte buffers).
3. **Opaque C pointers**: `Ptr[CVoid]` / `MutPtr[CVoid]` wrapped in nominal `type` handles (`pub type DlHandle = MutPtr[CVoid]`).
4. **C strings**: `CStr` paired with zero-alloc `.rodata` `c"..."` literals (`D-55`).
5. **Sizes & addresses**: `USize` / `ISize` (`S044`) and `pub type VirtAddr = USize` (`S045`).
- **HARD RULE (`S042`–`S045`)**: NEVER use bare `Int`/`Int64` for pointers, FFI handles, `void*`, or `char*`! Convert C `NULL`/`-1` immediately at the FFI adapter edge into `Option[T]` or `Result[T, E]`.

## Core Zero-Cost Systems Primitives
- **Nominal `type` + `where` + `T.try_from` (`D-54`/`D-64`)**: 0-byte runtime erasure; auto-synthesized `T.try_from(v) -> Option[T]` validates untrusted inputs; `.raw()` preserves `where` facts in L0Fast.
- **`@ffi.repr(UInt8|Int32)` unit enums (`D-60`)**: Replace integer opcode/tag `const` tables (`S047`) to gain `.tag()`, `Enum.from_tag(v)`, and `@deny(wildcard_match)` exhaustiveness (`E0301`/`E0302`).
- **`@linear pub record` typestates (`D-62`, `E0821`)**: Enforce exact-once consumption along every CFG path (including `?`, `break`, `return`); forbid holding live linear handles across `.await` (`E0862`). Keep internal handle fields package-private (`D-63`, `E0235`) so callers cannot forge tokens.
- **RAII handles (`ops.Drop`, `S052`)**: Stateful OS/FFI handles with `.close()` MUST implement idempotent `ops.Drop` (or be `@linear`) plus `.is_open()`.
- **Borrow & allocation contracts**: `@mem.no_heap` (zero heap allocation across call cone), `@mem.no_cow` (static zero-CoW hot-path gate, `E0860`), `@mem.view` / `@mem.borrows` cross-module borrow views (`E0880`–`E0886`), and `T.type.{size, align, offset_of}` for target-accurate C-ABI layouts (`D-76`).

## Verified Systems Examples (CI-Verified)

### 1. Nominal `type` + `try_from` & Typed C-ABI FFI (`Ptr`/`MutPtr`/`CStr`/`CVoid`/`USize`)
```taut
@derive(Eq, Ord, Hash)
pub type TcpPort = Int where self >= 1 && self <= 65535

@derive(Eq)
pub type FileStream = MutPtr[CVoid]

extern "C" fn fopen(path CStr, mode CStr) FileStream
extern "C" fn fread(dst MutPtr[CVoid], size USize, nmemb USize, stream FileStream) USize
extern "C" fn fclose(stream FileStream) CInt

pub pure fn parse_tcp_port(raw Int) Result[TcpPort, Text] {
    match TcpPort.try_from(raw) {
        Some(p) => Ok(p)
        None => Err("port out of range 1..65535")
    }
}

pub fn open_readonly_probe() FileStream {
    unsafe { fopen(c"config.dat", c"rb") }
}
```

### 2. `@ffi.repr(UInt8)` Unit Enum with `@deny(wildcard_match)`
```taut
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
pub enum IoStatus {
    Ready  = 0
    Parked = 1
    Closed = 2
}

impl IoStatus {
    @deny(wildcard_match)
    pub pure fn is_active(self) Bool {
        match self {
            IoStatus.Ready | IoStatus.Parked => true
            IoStatus.Closed => false
        }
    }
}
```

### 3. `@linear pub record` Typestate with Package-Private Fields (`E0821` + `E0235`)
```taut
@linear
pub record WritableBuf {
    addr MutPtr[CVoid]
    size USize
}

@linear
pub record SealedBuf {
    addr Ptr[CVoid]
    size USize
}

impl WritableBuf {
    pub fn seal(self) SealedBuf {
        let ro = self.addr.as(Ptr[CVoid])
        let n = self.size
        SealedBuf { addr = ro, size = n }
    }

    pub fn discard_buf(self) {
        discard self.size
    }
}

impl SealedBuf {
    pub fn release(self) USize {
        self.size
    }
}
```

### 4. `@mem.no_heap` + `.rodata` `b"..."` & RAII Handle Pattern
```taut
import std.mem

@mem.no_heap
@verify.checkfree
pub pure fn magic_byte_at(idx Int) UInt8
    requires idx >= 0 && idx < 4
{
    let hdr mem.Span[UInt8] = b"PING"
    hdr[idx]
}

pub record HandleGuard {
    open Bool
}

impl HandleGuard {
    pub pure fn open_new() HandleGuard {
        HandleGuard { open = true }
    }

    pub pure fn is_open(self) Bool {
        self.open
    }

    pub fn close(inout self) {
        self.open = false
    }
}
```
