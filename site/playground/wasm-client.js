/* Pure-Taut Wasm32 Browser Playground Bridge (zero imports, Perceus live_objects == 0). */
(function (global) {
  "use strict";

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8");

  let instancePromise = null;
  let cachedInstance = null;
  let cachedInfo = null;

  function writeText(ex, str) {
    const raw = encoder.encode(String(str));
    if (ex.taut_wasm_alloc_text_obj) {
      const h = ex.taut_wasm_alloc_text_obj(raw.length);
      const ptr = ex.taut_wasm_text_ptr(h);
      new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
      return h;
    }
    const ptr = ex.taut_wasm_alloc_bytes(raw.length);
    new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
    return ex.taut_wasm_text_from_mem(ptr, raw.length);
  }

  function readText(ex, handle) {
    const ptr = ex.taut_wasm_text_ptr(handle);
    const len = ex.taut_wasm_text_len(handle);
    return decoder.decode(new Uint8Array(ex.memory.buffer, ptr, len));
  }

  function freeHandle(ex, handle) {
    if (handle && ex.taut_wasm_rc_dec) {
      ex.taut_wasm_rc_dec(handle);
    }
  }

  async function instantiateWasm(wasmUrl) {
    const resp = await fetch(wasmUrl);
    if (!resp.ok) {
      throw new Error(`Failed to fetch ${wasmUrl} (HTTP ${resp.status})`);
    }
    if (typeof WebAssembly.instantiateStreaming === "function") {
      try {
        const { instance } = await WebAssembly.instantiateStreaming(resp.clone(), {});
        return instance;
      } catch {
        // Fallback when static host does not serve application/wasm MIME type
      }
    }
    const bytes = await resp.arrayBuffer();
    const { instance } = await WebAssembly.instantiate(bytes, {});
    return instance;
  }

  function execOnInstance(instance, reqObj) {
    const ex = instance.exports;
    const action = (reqObj && reqObj.action) ? String(reqObj.action) : "check";
    const source = (reqObj && reqObj.source != null) ? String(reqObj.source) : "";
    const strictOverflow = Boolean(reqObj && reqObj.strict_overflow);

    let inHandle = 0n;
    let outHandle = 0n;
    const t0 = typeof performance !== "undefined" ? performance.now() : Date.now();
    try {
      if (action === "info" && ex.playground_info_json) {
        outHandle = ex.playground_info_json();
      } else if (action === "check" && ex.playground_check_json) {
        inHandle = writeText(ex, source);
        outHandle = ex.playground_check_json(inHandle, strictOverflow ? 1n : 0n);
      } else if (action === "format" && ex.playground_format_json) {
        inHandle = writeText(ex, source);
        outHandle = ex.playground_format_json(inHandle);
      } else if (action === "mir" && ex.playground_mir_json) {
        inHandle = writeText(ex, source);
        outHandle = ex.playground_mir_json(inHandle);
      } else if (ex.playground_exec_json) {
        inHandle = writeText(ex, JSON.stringify(reqObj || { action }));
        outHandle = ex.playground_exec_json(inHandle);
      } else {
        throw new Error("Pure-Taut Wasm32 playground exports missing");
      }
      const elapsedMs = (typeof performance !== "undefined" ? performance.now() : Date.now()) - t0;
      const text = readText(ex, outHandle);
      const parsed = JSON.parse(text);
      parsed._elapsed_ms = Math.round(elapsedMs * 10) / 10;
      return parsed;
    } finally {
      freeHandle(ex, outHandle);
      freeHandle(ex, inHandle);
    }
  }

  const TautWasm = {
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
      res._live_objects = TautWasm.liveObjects();
      return res;
    },
    liveObjects() {
      if (!cachedInstance || !cachedInstance.exports.taut_wasm_live_objects) return 0;
      return Number(cachedInstance.exports.taut_wasm_live_objects());
    },
  };

  global.TautWasm = TautWasm;
  if (typeof module !== "undefined" && module.exports) {
    module.exports = TautWasm;
  }
})(typeof window !== "undefined" ? window : globalThis);
