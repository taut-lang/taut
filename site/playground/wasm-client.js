/* Pure-Taut Wasm32 Browser Playground Bridge (Kova Wasm32 + legacy compat, Perceus live_objects == 0). */
(function (global) {
  "use strict";

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8");
  const KBC_OBJ_META_TEXT = 360287970189639680n;
  const WASM_PAGE_BYTES = 65536;
  const INSTANCE_META = new WeakMap();

  let instancePromise = null;
  let cachedInstance = null;
  let cachedInfo = null;

  function createKovaWasmEnv() {
    let memory = null;
    let heapCursor = 0;
    let heapLimit = 0;
    const liveBlocks = new Map(); // ptr -> byteSize
    const freeLists = new Map(); // bucketSize -> number[]

    function bucketFor(aligned) {
      let b = 32;
      while (b < aligned && b < 1048576) b <<= 1;
      return b >= aligned ? b : aligned;
    }

    function initHeapIfNeeded() {
      if (heapCursor !== 0) return;
      const curBytes = memory.buffer.byteLength;
      // Place heap strictly above static data + 4 MiB stack region.
      heapCursor = Math.max(curBytes, 8 * 1024 * 1024);
      if (curBytes < heapCursor + 4 * 1024 * 1024) {
        const needPages = Math.ceil((heapCursor + 4 * 1024 * 1024 - curBytes) / WASM_PAGE_BYTES);
        memory.grow(needPages);
      }
      heapLimit = memory.buffer.byteLength;
    }

    function growFor(need) {
      initHeapIfNeeded();
      if (heapCursor + need <= heapLimit) return;
      const extraPages = Math.max(128, Math.ceil((heapCursor + need - heapLimit) / WASM_PAGE_BYTES));
      memory.grow(extraPages);
      heapLimit = memory.buffer.byteLength;
    }

    function allocBlock(szNum) {
      const aligned = Math.max(32, (szNum + 15) & ~15);
      const bucket = bucketFor(aligned);
      const fl = freeLists.get(bucket);
      if (fl && fl.length > 0) {
        const ptr = fl.pop();
        liveBlocks.set(ptr, bucket);
        return ptr;
      }
      growFor(bucket);
      const ptr = heapCursor;
      heapCursor += bucket;
      liveBlocks.set(ptr, bucket);
      return ptr;
    }

    function freeBlock(ptr) {
      if (!ptr) return;
      const bucket = liveBlocks.get(ptr);
      if (bucket === undefined) return;
      liveBlocks.delete(ptr);
      let fl = freeLists.get(bucket);
      if (!fl) {
        fl = [];
        freeLists.set(bucket, fl);
      }
      if (fl.length < 4096) {
        fl.push(ptr);
      }
    }

    const env = {
      malloc(sz) {
        return allocBlock(Number(sz));
      },
      free(ptr) {
        freeBlock(ptr >>> 0);
      },
      realloc(ptr, sz) {
        const p = ptr >>> 0;
        const n = Number(sz);
        if (!p) return allocBlock(n);
        const oldSz = liveBlocks.get(p) || 0;
        if (oldSz >= n && n > 0) return p;
        const np = allocBlock(n);
        if (oldSz > 0) {
          new Uint8Array(memory.buffer).copyWithin(np, p, p + Math.min(oldSz, n));
        }
        freeBlock(p);
        return np;
      },
      memcpy(dst, src, n) {
        const d = dst >>> 0;
        const s = src >>> 0;
        const len = Number(n);
        if (len > 0) {
          const mem = new Uint8Array(memory.buffer);
          mem.set(mem.subarray(s, s + len), d);
        }
        return d;
      },
      strlen(ptr) {
        const mem = new Uint8Array(memory.buffer);
        let i = ptr >>> 0;
        const start = i;
        while (mem[i] !== 0) i++;
        return BigInt(i - start);
      },
      strcmp(a, b) {
        const mem = new Uint8Array(memory.buffer);
        let pa = a >>> 0;
        let pb = b >>> 0;
        while (true) {
          const ca = mem[pa++];
          const cb = mem[pb++];
          if (ca !== cb) return ca < cb ? -1 : 1;
          if (ca === 0) return 0;
        }
      },
      strtod(s, endptr) {
        const mem = new Uint8Array(memory.buffer);
        let start = s >>> 0;
        let end = start;
        while (mem[end] !== 0) end++;
        const str = decoder.decode(mem.subarray(start, end));
        const val = Number.parseFloat(str);
        if (endptr) {
          new DataView(memory.buffer).setUint32(endptr >>> 0, end, true);
        }
        return Number.isNaN(val) ? 0.0 : val;
      },
    };

    return {
      env,
      bindMemory(mem) {
        memory = mem;
      },
      liveCount() {
        return liveBlocks.size;
      },
    };
  }

  function instantiateModuleSync(mod) {
    const imports = WebAssembly.Module.imports(mod);
    if (imports.length === 0) {
      return new WebAssembly.Instance(mod, {});
    }
    const host = createKovaWasmEnv();
    const instance = new WebAssembly.Instance(mod, { env: host.env });
    host.bindMemory(instance.exports.memory);
    INSTANCE_META.set(instance, host);
    return instance;
  }

  async function instantiateModule(mod) {
    const imports = WebAssembly.Module.imports(mod);
    if (imports.length === 0) {
      return WebAssembly.instantiate(mod, {});
    }
    const host = createKovaWasmEnv();
    const instance = await WebAssembly.instantiate(mod, { env: host.env });
    host.bindMemory(instance.exports.memory);
    INSTANCE_META.set(instance, host);
    return instance;
  }

  function writeText(instance, str) {
    const ex = instance.exports;
    const raw = encoder.encode(String(str));
    if (ex.taut_wasm_alloc_text_obj) {
      const h = ex.taut_wasm_alloc_text_obj(raw.length);
      const ptr = ex.taut_wasm_text_ptr(h);
      new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
      return h;
    }
    if (ex.taut_wasm_alloc_bytes && ex.taut_wasm_text_from_mem) {
      const ptr = ex.taut_wasm_alloc_bytes(raw.length);
      new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
      return ex.taut_wasm_text_from_mem(ptr, raw.length);
    }
    // Pure-Taut Kova Wasm32 16-byte headered NUL-terminated Text ABI:
    //   [raw + 0] = rc (i64 = 1), [raw + 8] = KBC_OBJ_META_TEXT, [raw + 16] = UTF-8 bytes + '\0'
    const host = INSTANCE_META.get(instance);
    if (!host) throw new Error("Wasm32 instance missing Kova host allocator metadata");
    const rawPtr = host.env.malloc(BigInt(raw.length + 17));
    const dv = new DataView(ex.memory.buffer);
    dv.setBigInt64(rawPtr, 1n, true);
    dv.setBigInt64(rawPtr + 8, KBC_OBJ_META_TEXT, true);
    const payPtr = rawPtr + 16;
    const mem = new Uint8Array(ex.memory.buffer);
    mem.set(raw, payPtr);
    mem[payPtr + raw.length] = 0;
    return payPtr;
  }

  function readText(instance, handle) {
    const ex = instance.exports;
    if (ex.taut_wasm_text_ptr && ex.taut_wasm_text_len) {
      const ptr = ex.taut_wasm_text_ptr(handle);
      const len = ex.taut_wasm_text_len(handle);
      return decoder.decode(new Uint8Array(ex.memory.buffer, ptr, len));
    }
    const ptr = Number(handle) >>> 0;
    const mem = new Uint8Array(ex.memory.buffer);
    let end = ptr;
    while (mem[end] !== 0) end++;
    return decoder.decode(mem.subarray(ptr, end));
  }

  function freeHandle(instance, handle) {
    if (!handle) return;
    const ex = instance.exports;
    if (ex.taut_wasm_rc_dec) {
      ex.taut_wasm_rc_dec(handle);
    } else if (ex.__mir_text_rc_dec) {
      ex.__mir_text_rc_dec(Number(handle) >>> 0);
    }
  }

  function liveObjectsOf(instance) {
    if (!instance) return 0;
    const ex = instance.exports;
    if (ex.taut_wasm_live_objects) {
      return Number(ex.taut_wasm_live_objects());
    }
    const host = INSTANCE_META.get(instance);
    return host ? host.liveCount() : 0;
  }

  async function instantiateWasm(wasmUrl) {
    const resp = await fetch(wasmUrl);
    if (!resp.ok) {
      throw new Error(`Failed to fetch ${wasmUrl} (HTTP ${resp.status})`);
    }
    const bytes = await resp.arrayBuffer();
    const mod = await WebAssembly.compile(bytes);
    return instantiateModule(mod);
  }

  function execOnInstance(instance, reqObj) {
    const ex = instance.exports;
    const action = (reqObj && reqObj.action) ? String(reqObj.action) : "check";
    const source = (reqObj && reqObj.source != null) ? String(reqObj.source) : "";
    const strictOverflow = Boolean(reqObj && reqObj.strict_overflow);

    let inHandle = 0;
    let outHandle = 0;
    const t0 = typeof performance !== "undefined" ? performance.now() : Date.now();
    try {
      if (action === "info" && ex.playground_info_json) {
        outHandle = ex.playground_info_json();
      } else if (action === "check" && ex.playground_check_json) {
        inHandle = writeText(instance, source);
        outHandle = ex.playground_check_json(inHandle, strictOverflow ? 1n : 0n);
      } else if (action === "format" && ex.playground_format_json) {
        inHandle = writeText(instance, source);
        outHandle = ex.playground_format_json(inHandle);
      } else if (action === "mir" && ex.playground_mir_json) {
        inHandle = writeText(instance, source);
        outHandle = ex.playground_mir_json(inHandle);
      } else if (ex.playground_exec_json) {
        inHandle = writeText(instance, JSON.stringify(reqObj || { action }));
        outHandle = ex.playground_exec_json(inHandle);
      } else {
        throw new Error("Pure-Taut Wasm32 playground exports missing");
      }
      const elapsedMs = (typeof performance !== "undefined" ? performance.now() : Date.now()) - t0;
      const text = readText(instance, outHandle);
      const parsed = JSON.parse(text);
      parsed._elapsed_ms = Math.round(elapsedMs * 10) / 10;
      return parsed;
    } finally {
      freeHandle(instance, outHandle);
      freeHandle(instance, inHandle);
    }
  }

  const TautWasm = {
    instantiateModule,
    instantiateModuleSync,
    liveObjectsOf,
    execOnInstance,
    load(wasmUrl) {
      if (!instancePromise) {
        instancePromise = instantiateWasm(wasmUrl || "./taut_playground.wasm").then((inst) => {
          cachedInstance = inst;
          cachedInfo = execOnInstance(inst, { action: "info" });
          return inst;
        });
      }
      return instancePromise;
    },
    async info(wasmUrl) {
      await TautWasm.load(wasmUrl);
      return cachedInfo;
    },
    async exec(action, source, opts, wasmUrl) {
      const inst = await TautWasm.load(wasmUrl);
      const req = { action, source: source || "" };
      if (opts && typeof opts === "object" && opts.strict_overflow) {
        req.strict_overflow = true;
      } else if (typeof opts === "string" && opts) {
        req.entry = opts;
      }
      const res = execOnInstance(inst, req);
      res._live_objects = liveObjectsOf(inst);
      return res;
    },
    liveObjects() {
      return liveObjectsOf(cachedInstance);
    },
  };

  global.TautWasm = TautWasm;
  if (typeof module !== "undefined" && module.exports) {
    module.exports = TautWasm;
  }
})(typeof window !== "undefined" ? window : globalThis);
