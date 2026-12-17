//! Verifier Builtin Firewall & OOP Replacement Hints (`taut-verify`).
//!
//! Declarative signatures, purity/allocation/unsafe effects, surface tiers, and target support
//! declarations live in the single shared registry [`taut_syntax::builtins`].

pub use taut_syntax::builtins::{
    BUILTIN_DECLS as BUILTIN_SIGS, BuiltinDecl as BuiltinSig, BuiltinTier, builtin_tier,
    core_builtin_names, is_unsafe_builtin, lookup_builtin_decl as lookup_builtin,
};

/// Returns `true` if `name` is a low-level `StdIntrinsic` that must NOT be called
/// directly outside `std/` (enforced as `E0217` by the verifier).
///
/// Language-level stackless async/FFI primitives (`yield_val`, `block_on`, `async_task`,
/// `c_fn_ptr`) and `@gpu.kernel` intrinsics (`gpu_*`) remain callable in user code.
pub fn is_firewalled_std_intrinsic(name: &str) -> bool {
    if builtin_tier(name) != Some(BuiltinTier::StdIntrinsic) {
        return false;
    }
    !matches!(
        name,
        "yield_val"
            | "block_on"
            | "async_task"
            | "c_fn_ptr"
            | "c_call_ptr"
            | "c_call_ptr_pair"
            | "atomic_load_raw"
            | "atomic_store_raw"
            | "atomic_xchg_raw"
            | "atomic_fetch_add_raw"
            | "atomic_fetch_sub_raw"
            | "atomic_cas_raw"
            | "atomic_cas_val_raw"
            | "atomic_fence"
            | "static_addr"
            | "raw_asm"
            | "asm_memory_barrier"
            | "float_fmt_fixed"
            | "int_fmt_radix"
            | "str_concat"
    )
}

/// Returns a concise OOP / `std.*` replacement suggestion for a firewalled `StdIntrinsic`.
pub fn std_intrinsic_replacement_hint(name: &str) -> &'static str {
    match name {
        "list_filled" => "use `List.filled(n, val)` or `List[T].filled(n, val)` instead",
        "list_pop_shrink" => "use `xs.pop()` instead",
        "list_clear" => "use `xs.clear()` instead",
        "list_extend" => "use `xs.extend(other)` instead",
        "list_slice" => "use `xs[start..end]` instead",
        "list_data_ptr" => "use `xs.as_ptr()` or `std.ffi.with_list_*_slice(xs, |ptr, n| ...)` instead",
        "list_elem_stride" => "use `std.ffi.with_list_*_slice(xs, |ptr, n| ...)` instead",
        "byte_at" => "use `s.byte_at(i)` instead",
        "str_slice" => "use `s[start..end]` instead",
        "str_concat" => "use `a ++ b` instead",
        "byte_to_text" => "use `Text.from_byte(b)` or `text.from_byte(b)` instead",
        "int_to_text" => "use `Text.from_int(n)`, `text.from_int(n)`, or `n.to_text()` instead",
        "float_to_text" => "use `Text.from_float(x)`, `text.from_float(x)`, or `x.to_text()` instead",
        "f32_to_text" => "use `Text.from_f32(x)`, `text.from_f32(x)`, or `x.to_text()` instead",
        "int_to_float" => "use `n.as(Float)` instead",
        "float_to_int" => "use `x.as!(Int)` or `x.trunc_to_int()` instead",
        "parse_float" => "use `Float.parse(s)` (`Result[Float, Text]`) or `Float.parse_lossy(s)` instead",
        "parse_f32" => "use `Float32.parse(s)` (`Result[Float32, Text]`) or `Float32.parse_lossy(s)` instead",
        "float_is_nan" => "use `x.is_nan()` instead",
        "is_finite" => "use `x.is_finite()` instead",
        "float_bits" | "f64_to_bits" => "use `x.to_bits()` instead",
        "f64_from_bits" => "use `Float.from_bits(bits)` instead",
        "f32_to_bits" => "use `x.to_bits()` instead",
        "f32_from_bits" => "use `Float32.from_bits(bits)` instead",
        "math_sqrt" | "math_exp" | "math_log" | "math_sin" | "math_cos" | "math_tanh"
        | "math_pow" | "math_fma" => "use `x.sqrt()`, `x.exp()`, `x.ln()`, `x.sin()`, `x.cos()`, `x.tanh()`, `x.pow(y)`, or `x.fma(b, c)` instead",
        "clz" | "ctz" | "popcnt" | "bswap16" | "bswap32" | "bswap64" | "rotl64" | "rotr64"
        | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
        | "saturating_sub" | "saturating_mul" => "use the scalar OOP method (`x.clz()`, `x.ctz()`, `x.popcnt()`, `x.bswap()`, `x.rotl(k)`, `x.wrapping_add(y)`, etc.) instead",
        "text_to_bytes" => "use `s.to_bytes()` or `Bytes.from_text(s)` instead",
        "text_cstr_ptr" => "use `s.as_cstr_ptr()` instead",
        "cstr_to_text" => "use `Text.from_cstr(ptr)` instead",
        "bytes_new" => "use `Bytes.new(cap)` instead",
        "bytes_filled" => "use `Bytes.filled(n, byte)` instead",
        "bytes_len" => "use `b.len()` or `len(b)` instead",
        "bytes_get" => "use `b[i]` instead",
        "bytes_set" => "use `b[i] = v` instead",
        "bytes_push" => "use `b.push(v)` instead",
        "bytes_to_text" => "use `b.to_text()` instead",
        "bytes_slice_to_text" => "use `b.slice_to_text(start, end)` instead",
        "bytes_eq_range" => "use `b.eq_range(off, other, other_off, len)` instead",
        "bytes_eq_text_range" => "use `b.eq_text_range(off, len, s)` instead",
        "bytes_copy_range" => "use `b.copy_range(dst_off, src, src_off, len)` instead",
        "bytes_append" => "use `b.append(other)` instead",
        "bytes_push_text" => "use `b.push_text(s)` instead",
        "bytes_append_range" => "use `b.append_range(src, start, count)` instead",
        "bytes_clear" => "use `b.clear()` instead",
        "bytes_ptr" => "use `b.as_ptr()` instead",
        "null_ptr" => "use `Ptr[T].null()` or `MutPtr[T].null()` instead",
        "ptr_is_null" => "use `p.is_null()` instead",
        "ptr_of" => "use `Ptr.of(x)` instead",
        "mut_ptr_of" => "use `MutPtr.of(x)` instead",
        "ptr_add" => "use `p.add(n)` instead",
        "ptr_read" => "use `p.read()` instead",
        "ptr_write" => "use `p.write(v)` instead",
        "volatile_read" => "use `p.read_volatile()` instead",
        "volatile_write" => "use `p.write_volatile(v)` instead",
        "raw_alloc" | "raw_free" | "raw_memcpy" | "raw_memset" | "raw_memcmp" => {
            "import `std.mem` and use `mem.alloc`/`mem.free`/`mem.memcpy`/`mem.memset`/`mem.memcmp`"
        }
        "atomic_new" | "atomic_load" | "atomic_store" | "atomic_fetch_add" | "atomic_fetch_sub"
        | "atomic_cas" | "atomic_swap" => {
            "use `AtomicInt.new(v)` and `a.load/store/fetch_add/fetch_sub/cas/swap(...)` instead"
        }
        "mutex_new" | "mutex_lock" | "mutex_unlock" | "mutex_get" | "mutex_set" => {
            "use `Mutex.new(v)` and `m.lock/unlock/get/set(...)` instead"
        }
        "chan_new" | "chan_bounded" | "chan_send" | "chan_try_send" | "chan_recv"
        | "chan_try_recv" | "chan_close" => {
            "use `Channel.new()` / `Channel.bounded(cap)` and `ch.send/recv/try_send/try_recv/close(...)` instead"
        }
        "weak_new" | "weak_upgrade" | "weak_is_alive" => {
            "use `Weak.new(v)` and `w.upgrade()` / `w.is_alive()` instead"
        }
        "rc_freeze_immortal" | "rc_is_immortal" => {
            "import `std.sync` and use `sync.Frozen.new(v)` instead"
        }
        s if s.starts_with("bytes_") => "use `Bytes` methods (`b.read_u32_le(off)`, `b.write_u32_le(off, v)`, `b.push_u32_le(v)`, etc.) instead",
        s if s.starts_with("buf_") => "import `std.text.builder` and use `builder.TextBuilder.new()` instead",
        s if s.starts_with("sys_fs_") || s == "sys_read_file" || s == "sys_write_file" || s == "sys_file_ok" => {
            "import `std.os.fs` and use `fs.*` APIs instead"
        }
        s if s.starts_with("sys_env") || s.starts_with("sys_set_env") || s == "sys_cwd" => {
            "import `std.os.env` and use `env.*` APIs instead"
        }
        "sys_args" => "import `std.os.args` and use `args.argv()` / `args.raw_args()` / `args.program_args()` instead",
        "sys_random_bytes" => "import `std.crypto` and use `crypto.random_bytes(n)` instead",
        "ct_barrier_int" => "import `std.crypto` and use `crypto.ct_eq_bytes` / `crypto.ct_eq` instead",
        s if s.starts_with("sys_exec") => "import `std.os.process` and use `process.*` APIs instead",
        s if s.starts_with("sys_write_") || s.starts_with("sys_read_") || s == "sys_is_eof" => {
            "import `std.os.io` (or use `print(...)`) instead"
        }
        s if s.starts_with("sys_http_") => "import `std.net.http` instead",
        s if s.starts_with("net_") => "import `std.os.net` instead",
        s if s.starts_with("reactor_") => "import `std.net.reactor` instead",
        s if s.starts_with("time_") => "import `std.time` and use `time.*` APIs instead",
        s if s.starts_with("sys_condvar_") || s.starts_with("sys_atomic_") => {
            "import `std.sync` and use `sync.Condvar` / `sync.atomic_wait32` / `sync.atomic_wait64` / `sync.atomic_notify` / `sync.atomic_mem_*` instead"
        }
        s if s.starts_with("thread_") => "import `std.sync` and use `sync.thread_start` / `sync.sleep_ms` / `sync.hw_concurrency` instead",
        s if s.starts_with("task_") || s.starts_with("sched_") => "import `std.sync.sched` and use `sched.*` APIs instead",
        s if s.starts_with("simd_") => "import `std.simd` and use `Float32x4`/`Float32x8`/`Float64x4`/`Int32x4`/`Int64x4`/`UInt8x16` OOP methods instead",
        _ => "use the corresponding OOP method or `std.*` module API instead of calling low-level runtime intrinsics directly",
    }
}
