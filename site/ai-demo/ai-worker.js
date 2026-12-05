// Dedicated Module Worker for Taut's 100% Taut-Compiled In-Browser LLM Engine
// Imports ONLY compiler-generated ESM artifacts:
//   - ./taut_ai_engine.mjs + ./taut_ai_engine.wasm (52 KB Wasm32 SIMD Perceus engine)
//   - ./taut_ai_gpu.mjs    (22 KB zero-extension WebGPU WGSL shaders + ESM host)
// Zero external ML runtime dependencies (no ONNX Runtime, no Transformers.js).

import { loadTautWasm } from './taut_ai_engine.mjs';
import { createTautWebGpu } from './taut_ai_gpu.mjs';

const CACHE_NAME = 'taut-gguf-cache-v1';
const MAX_CTX = 1024;
const PARAM_STRIDE = 256; // Guaranteed WebGPU minUniformBufferOffsetAlignment

const MODELS = {
  'qwen2.5-0.5b': {
    id: 'qwen2.5-0.5b',
    name: 'Qwen2.5-0.5B-Instruct (Q4_0)',
    repo: 'Qwen/Qwen2.5-0.5B-Instruct-GGUF',
    file: 'qwen2.5-0.5b-instruct-q4_0.gguf',
    approxBytes: 428695808,
    systemPrompt: 'You are Qwen, a concise and accurate bilingual AI assistant running locally via Taut WebGPU & Wasm32.',
  },
  'smollm2-135m': {
    id: 'smollm2-135m',
    name: 'SmolLM2-135M-Instruct (Q4_0)',
    repo: 'bartowski/SmolLM2-135M-Instruct-GGUF',
    file: 'SmolLM2-135M-Instruct-Q4_0.gguf',
    approxBytes: 91926016,
    systemPrompt: 'You are a concise, helpful AI assistant running locally via Taut WebGPU & Wasm32.',
  },
  'smollm2-360m': {
    id: 'smollm2-360m',
    name: 'SmolLM2-360M-Instruct (Q8_0)',
    repo: 'HuggingFaceTB/SmolLM2-360M-Instruct-GGUF',
    file: 'smollm2-360m-instruct-q8_0.gguf',
    approxBytes: 386416640,
    systemPrompt: 'You are a concise, helpful AI assistant running locally via Taut WebGPU & Wasm32.',
  },
};

const _yieldChannel = new MessageChannel();
let _yieldResolve = null;
_yieldChannel.port1.onmessage = () => {
  const fn = _yieldResolve;
  _yieldResolve = null;
  if (fn) fn();
};
function yieldToEventLoop() {
  return new Promise((resolve) => {
    _yieldResolve = resolve;
    _yieldChannel.port2.postMessage(null);
  });
}

let engine = null;
let wasmSizeBytes = 0;
let activeSession = null;
let stopRequested = false;
let busy = false;

function u32ToF32(u) {
  const b = new ArrayBuffer(4);
  new Uint32Array(b)[0] = u >>> 0;
  return new Float32Array(b)[0];
}

function cacheUrlFor(model) {
  return `https://taut-cache.local/gguf/${model.id}/${model.file}`;
}

function downloadUrlFor(model, host) {
  const base = (host || 'https://huggingface.co/').replace(/\/+$/, '');
  return `${base}/${model.repo}/resolve/main/${model.file}`;
}

async function ensureWasmEngine() {
  if (engine) return engine;
  const wasmUrl = new URL('./taut_ai_engine.wasm', import.meta.url);
  const resp = await fetch(wasmUrl);
  if (!resp.ok) throw new Error(`Failed to fetch taut_ai_engine.wasm (HTTP ${resp.status})`);
  const bytes = await resp.arrayBuffer();
  wasmSizeBytes = bytes.byteLength;
  engine = await loadTautWasm(bytes);
  return engine;
}

async function detectHardware() {
  let hasWebGpu = false;
  let gpuInfo = '';
  let maxStorageMB = 0;
  if (typeof navigator !== 'undefined' && 'gpu' in navigator && navigator.gpu) {
    try {
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
      if (adapter) {
        hasWebGpu = true;
        maxStorageMB = Math.floor((adapter.limits?.maxStorageBufferBindingSize || 0) / (1024 * 1024));
        const info = adapter.info || (typeof adapter.requestAdapterInfo === 'function' ? await adapter.requestAdapterInfo() : null);
        if (info) {
          gpuInfo = [info.vendor, info.architecture, info.description].filter(Boolean).join(' ').trim();
        }
      }
    } catch {
      hasWebGpu = false;
    }
  }
  // Probe Wasm32 SIMD support (Baseline Widely Available)
  const simdProbe = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 123, 3, 2, 1, 0, 10, 10, 1, 8, 0, 65, 0, 253, 15, 253, 98, 11]);
  const hasWasmSimd = typeof WebAssembly !== 'undefined' && WebAssembly.validate(simdProbe);
  return { hasWebGpu, gpuInfo, maxStorageMB, hasWasmSimd };
}

async function inspectCache() {
  const status = {};
  for (const id of Object.keys(MODELS)) status[id] = { cached: false, bytes: 0 };
  if (typeof caches === 'undefined') return status;
  try {
    const cache = await caches.open(CACHE_NAME);
    for (const model of Object.values(MODELS)) {
      const match = await cache.match(cacheUrlFor(model));
      if (match) {
        const len = Number(match.headers.get('Content-Length') || 0) || model.approxBytes;
        status[model.id] = { cached: true, bytes: len };
      }
    }
  } catch {
    // Private browsing or non-secure context without Cache API
  }
  return status;
}

async function clearModelCache(modelId) {
  if (typeof caches === 'undefined') return;
  try {
    const cache = await caches.open(CACHE_NAME);
    if (modelId && MODELS[modelId]) {
      await cache.delete(cacheUrlFor(MODELS[modelId]));
    } else {
      await caches.delete(CACHE_NAME);
    }
  } catch {
    // Ignore
  }
}

async function fetchOrLoadCachedGguf(model, mirrorHost) {
  const cUrl = cacheUrlFor(model);
  if (typeof caches !== 'undefined') {
    try {
      const cache = await caches.open(CACHE_NAME);
      const cached = await cache.match(cUrl);
      if (cached) {
        self.postMessage({ type: 'progress', phase: 'cache', label: `Reading ${model.file} from local cache...`, pct: 45 });
        const buf = await cached.arrayBuffer();
        self.postMessage({ type: 'progress', phase: 'cache', label: `Loaded ${(buf.byteLength / 1048576).toFixed(1)} MiB from cache`, pct: 75 });
        return new Uint8Array(buf);
      }
    } catch {
      // Cache unavailable; fall back to network fetch
    }
  }

  const url = downloadUrlFor(model, mirrorHost);
  self.postMessage({ type: 'progress', phase: 'download', label: `Connecting to ${new URL(url).host}...`, pct: 1 });
  const resp = await fetch(url, { mode: 'cors', credentials: 'omit' });
  if (!resp.ok) {
    throw new Error(`Download failed (HTTP ${resp.status}) from ${new URL(url).host}. Try switching Weight Download Host.`);
  }

  const total = Number(resp.headers.get('Content-Length') || 0) || model.approxBytes;
  const reader = resp.body.getReader();
  const chunks = [];
  let received = 0;
  let lastReport = performance.now();
  const tStart = lastReport;

  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    chunks.push(value);
    received += value.byteLength;
    const now = performance.now();
    if (now - lastReport >= 110) {
      const pct = Math.min(82, Math.round((received / Math.max(1, total)) * 82));
      const elapsedSec = Math.max(0.1, (now - tStart) / 1000);
      const mbps = (received / 1048576) / elapsedSec;
      self.postMessage({
        type: 'progress',
        phase: 'download',
        label: `${(received / 1048576).toFixed(1)} / ${(total / 1048576).toFixed(1)} MiB (${mbps.toFixed(1)} MiB/s)`,
        pct,
      });
      lastReport = now;
    }
  }

  const bytes = new Uint8Array(received);
  let off = 0;
  for (const ch of chunks) {
    bytes.set(ch, off);
    off += ch.byteLength;
  }

  // Persist to browser Cache API for instant offline reloads
  if (typeof caches !== 'undefined') {
    try {
      self.postMessage({ type: 'progress', phase: 'cache', label: 'Saving weights to browser Cache API...', pct: 84 });
      const cache = await caches.open(CACHE_NAME);
      await cache.put(
        cUrl,
        new Response(bytes, {
          headers: {
            'Content-Type': 'application/octet-stream',
            'Content-Length': String(bytes.byteLength),
          },
        }),
      );
    } catch {
      // Quota exceeded or private mode — still run from memory
    }
  }
  return bytes;
}

function disposeSession(sess) {
  if (!sess) return;
  try {
    if (sess.gpu) {
      for (const b of sess.gpu.buffers) {
        try { b.destroy(); } catch {}
      }
      try { sess.gpu.device.destroy(); } catch {}
    }
    if (sess.cpu && engine) {
      for (const h of sess.cpu.handles) engine.freeHandle(h);
    }
    if (sess.tokHandle && engine) {
      engine.freeHandle(sess.tokHandle);
    }
  } catch {
    // Best effort cleanup
  }
}

function parseGgufWithFallback(eng, bytes) {
  let hdrLimit = Math.min(bytes.byteLength, 8 * 1024 * 1024);
  let meta = JSON.parse(eng.parse_gguf_header_json(bytes.subarray(0, hdrLimit)));
  if (!meta.ok || meta.data_start > hdrLimit) {
    hdrLimit = Math.min(bytes.byteLength, 32 * 1024 * 1024);
    meta = JSON.parse(eng.parse_gguf_header_json(bytes.subarray(0, hdrLimit)));
  }
  if (!meta.ok) {
    throw new Error(`Invalid GGUF file: ${meta.error || 'header parse failed'}`);
  }
  if (!meta.n_layers || !meta.d_model || !meta.n_heads) {
    throw new Error(`Unsupported GGUF metadata (arch=${meta.arch}, layers=${meta.n_layers})`);
  }
  return { meta, hdrSlice: bytes.subarray(0, Math.min(bytes.byteLength, Math.max(hdrLimit, meta.data_start))) };
}

function gemvEntryForType(ty, name) {
  if (ty === 2) return 'k_q4_0_gemv';
  if (ty === 3) return 'k_q4_1_gemv';
  if (ty === 8) return 'k_q8_0_gemv';
  throw new Error(`Unsupported quantization type ${ty} for tensor "${name}". Supported GGUF weight types: Q4_0 (2), Q4_1 (3), Q8_0 (8).`);
}

function writeParamSlot(i32View, f32View, slotIdx, ints, floats = []) {
  const base = (slotIdx * PARAM_STRIDE) >> 2;
  for (let i = 0; i < 8; i++) i32View[base + i] = ints[i] || 0;
  for (let i = 0; i < 4; i++) f32View[base + 8 + i] = floats[i] || 0;
}

async function buildWebGpuBackend(meta, bytes) {
  const gpu = await createTautWebGpu();
  const device = gpu.device;
  const buffers = [];
  let gpuLost = false;
  let gpuErrorMsg = '';

  device.addEventListener('uncapturederror', (ev) => {
    gpuLost = true;
    gpuErrorMsg = ev.error?.message || 'WebGPU uncaptured error';
  });
  device.lost.then((info) => {
    if (info.reason !== 'destroyed') {
      gpuLost = true;
      gpuErrorMsg = info.message || 'WebGPU device lost';
    }
  });

  device.pushErrorScope('out-of-memory');
  device.pushErrorScope('validation');

  const maxBind = Math.min(
    device.limits.maxStorageBufferBindingSize || 128 * 1024 * 1024,
    device.limits.maxBufferSize || 256 * 1024 * 1024,
  );
  const weightMap = new Map();
  let totalWeightBytes = 0;

  // Upload tensors directly into GPUBuffers, auto-chunking rows if a tensor exceeds maxStorageBufferBindingSize
  for (const t of meta.tensors) {
    const start = meta.data_start + t.rel_off;
    const slice = bytes.subarray(start, start + t.bytes);
    totalWeightBytes += t.bytes;

    if (t.bytes <= maxBind || t.d1 <= 1) {
      const buf = gpu.makeBuffer(slice, GPUBufferUsage.STORAGE);
      buffers.push(buf);
      weightMap.set(t.name, { ...t, chunks: [{ buf, nRows: t.d1, rowOffset: 0 }] });
    } else {
      const rowBytes = Math.round(t.bytes / t.d1);
      // Align chunk rows to multiple of 4 (matches 4-row/WG GEMV and guarantees 4-byte row byte offsets)
      const maxRows = Math.max(4, Math.floor(maxBind / rowBytes / 4) * 4);
      const chunks = [];
      for (let r0 = 0; r0 < t.d1; r0 += maxRows) {
        const nRows = Math.min(maxRows, t.d1 - r0);
        const cSlice = slice.subarray(r0 * rowBytes, (r0 + nRows) * rowBytes);
        const buf = gpu.makeBuffer(cSlice, GPUBufferUsage.STORAGE);
        buffers.push(buf);
        chunks.push({ buf, nRows, rowOffset: r0 });
      }
      weightMap.set(t.name, { ...t, chunks });
    }
  }

  const dModel = meta.d_model;
  const dFf = meta.d_ff;
  const nLayers = meta.n_layers;
  const nHeads = meta.n_heads;
  const nKv = meta.n_kv;
  const hd = meta.head_dim;
  const qDim = nHeads * hd;
  const kvDim = nKv * hd;
  const vocab = meta.vocab_size;
  const rmsEps = u32ToF32(meta.rms_eps_u32);
  const ropeTheta = u32ToF32(meta.rope_theta_u32);
  const isNeox = meta.arch === 'qwen2' ? 1 : 0;
  const invSqrtHd = 1.0 / Math.sqrt(hd);

  function allocStorage(numElements, extraUsage = 0) {
    const buf = device.createBuffer({
      size: Math.max(16, Math.ceil((numElements * 4) / 4) * 4),
      usage: GPUBufferUsage.STORAGE | extraUsage,
    });
    buffers.push(buf);
    return buf;
  }

  const xBuf = allocStorage(dModel);
  const xnBuf = allocStorage(dModel);
  const qBuf = allocStorage(qDim);
  const kBuf = allocStorage(kvDim);
  const vBuf = allocStorage(kvDim);
  const attnBuf = allocStorage(qDim);
  const gateBuf = allocStorage(dFf);
  const upBuf = allocStorage(dFf);
  const logitsBuf = allocStorage(vocab, GPUBufferUsage.COPY_SRC);
  const partValBuf = allocStorage(64);
  const partIdxBuf = allocStorage(64);
  const tokOutBuf = allocStorage(4, GPUBufferUsage.COPY_SRC);

  const kvLayerFloats = nKv * MAX_CTX * hd;
  const kCacheBuf = allocStorage(nLayers * kvLayerFloats);
  const vCacheBuf = allocStorage(nLayers * kvLayerFloats);

  const tokStageBuf = device.createBuffer({
    size: 16,
    usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
  });
  buffers.push(tokStageBuf);

  const logitsStageBuf = device.createBuffer({
    size: Math.max(16, vocab * 4),
    usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
  });
  buffers.push(logitsStageBuf);

  // Dynamic parameter slab: slot 0 = embed, slots 1..2*nLayers = (rope_kv, gqa_attn) per layer
  const dynSlots = 1 + 2 * nLayers;
  const dynArrayBuf = new ArrayBuffer(dynSlots * PARAM_STRIDE);
  const dynI32 = new Int32Array(dynArrayBuf);
  const dynF32 = new Float32Array(dynArrayBuf);
  const dynParamBuf = device.createBuffer({
    size: dynArrayBuf.byteLength,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
  });
  buffers.push(dynParamBuf);

  // Static parameter slab (generous upper bound: 16 slots/layer + 12 tail)
  const staticEntries = [];
  function allocStaticSlot(ints, floats = []) {
    const idx = staticEntries.length;
    staticEntries.push({ ints, floats });
    return idx;
  }

  // First pass: collect static parameter slots so we can allocate exact staticParamBuf
  const staticOpsSpec = [];
  const layerOpsSpec = [];

  const embT = weightMap.get('token_embd.weight');
  if (!embT) throw new Error('GGUF missing token_embd.weight');
  const embEntry = embT.ty === 2 ? 'k_embed_q4_0' : embT.ty === 8 ? 'k_embed_q8_0' : null;
  if (!embEntry) throw new Error(`Unsupported token_embd.weight type ${embT.ty}`);

  // Pre-fill constant fields of dynamic slots
  writeParamSlot(dynI32, dynF32, 0, [0, dModel]);
  for (let l = 0; l < nLayers; l++) {
    const kvOff = l * kvLayerFloats;
    writeParamSlot(dynI32, dynF32, 1 + l * 2, [0, nHeads, nKv, hd, isNeox, kvOff, MAX_CTX], [ropeTheta]);
    writeParamSlot(dynI32, dynF32, 2 + l * 2, [1, nHeads, nKv, hd, kvOff, MAX_CTX], [invSqrtHd]);
  }

  function pushGemvOps(list, tInfo, inBuf, outBuf, addOut) {
    const entry = gemvEntryForType(tInfo.ty, tInfo.name);
    for (const ch of tInfo.chunks) {
      const slot = allocStaticSlot([ch.nRows, tInfo.d0, addOut, ch.rowOffset]);
      list.push({
        entry,
        wgX: Math.ceil(ch.nRows / 4),
        bindings: [ch.buf, inBuf, outBuf, { staticSlot: slot }],
      });
    }
  }

  for (let l = 0; l < nLayers; l++) {
    const p = `blk.${l}.`;
    const attnNorm = weightMap.get(p + 'attn_norm.weight');
    const wQ = weightMap.get(p + 'attn_q.weight');
    const wK = weightMap.get(p + 'attn_k.weight');
    const wV = weightMap.get(p + 'attn_v.weight');
    const wO = weightMap.get(p + 'attn_output.weight');
    const ffnNorm = weightMap.get(p + 'ffn_norm.weight');
    const wGate = weightMap.get(p + 'ffn_gate.weight');
    const wUp = weightMap.get(p + 'ffn_up.weight');
    const wDown = weightMap.get(p + 'ffn_down.weight');

    if (!attnNorm || !wQ || !wK || !wV || !wO || !ffnNorm || !wGate || !wUp || !wDown) {
      throw new Error(`Missing required layer-${l} weights in GGUF`);
    }

    const normSlot = allocStaticSlot([dModel], [rmsEps]);
    layerOpsSpec.push({ entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, attnNorm.chunks[0].buf, xnBuf, { staticSlot: normSlot }] });

    pushGemvOps(layerOpsSpec, wQ, xnBuf, qBuf, 0);
    if (weightMap.has(p + 'attn_q.bias')) {
      const bs = allocStaticSlot([qDim]);
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(qDim / 64), bindings: [qBuf, weightMap.get(p + 'attn_q.bias').chunks[0].buf, { staticSlot: bs }] });
    }
    pushGemvOps(layerOpsSpec, wK, xnBuf, kBuf, 0);
    if (weightMap.has(p + 'attn_k.bias')) {
      const bs = allocStaticSlot([kvDim]);
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(kvDim / 64), bindings: [kBuf, weightMap.get(p + 'attn_k.bias').chunks[0].buf, { staticSlot: bs }] });
    }
    pushGemvOps(layerOpsSpec, wV, xnBuf, vBuf, 0);
    if (weightMap.has(p + 'attn_v.bias')) {
      const bs = allocStaticSlot([kvDim]);
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(kvDim / 64), bindings: [vBuf, weightMap.get(p + 'attn_v.bias').chunks[0].buf, { staticSlot: bs }] });
    }

    // RoPE + KV Cache store (dynamic slot 1 + l*2)
    layerOpsSpec.push({
      entry: 'k_rope_kv',
      wgX: Math.ceil((nHeads * (hd >> 1)) / 64),
      bindings: [qBuf, kBuf, vBuf, kCacheBuf, vCacheBuf, { dynSlot: 1 + l * 2 }],
    });
    // GQA Attention (dynamic slot 2 + l*2)
    layerOpsSpec.push({
      entry: 'k_gqa_attn',
      wgX: nHeads,
      bindings: [qBuf, kCacheBuf, vCacheBuf, attnBuf, { dynSlot: 2 + l * 2 }],
    });
    // Attention Output projection + Fused Residual Add (`addOut = 1`)
    pushGemvOps(layerOpsSpec, wO, attnBuf, xBuf, 1);

    // FFN RMSNorm + SwiGLU MLP + Fused Residual Add (`addOut = 1`)
    const fnormSlot = allocStaticSlot([dModel], [rmsEps]);
    layerOpsSpec.push({ entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, ffnNorm.chunks[0].buf, xnBuf, { staticSlot: fnormSlot }] });
    pushGemvOps(layerOpsSpec, wGate, xnBuf, gateBuf, 0);
    pushGemvOps(layerOpsSpec, wUp, xnBuf, upBuf, 0);
    const swiSlot = allocStaticSlot([dFf]);
    layerOpsSpec.push({ entry: 'k_swiglu', wgX: Math.ceil(dFf / 64), bindings: [gateBuf, upBuf, { staticSlot: swiSlot }] });
    pushGemvOps(layerOpsSpec, wDown, gateBuf, xBuf, 1);
  }

  // Output norm + LM head
  const outNorm = weightMap.get('output_norm.weight');
  const lmHead = weightMap.get('output.weight') || embT;
  const logitsOpsSpec = [];
  const outNormSlot = allocStaticSlot([dModel], [rmsEps]);
  logitsOpsSpec.push({ entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, outNorm.chunks[0].buf, xnBuf, { staticSlot: outNormSlot }] });
  pushGemvOps(logitsOpsSpec, lmHead, xnBuf, logitsBuf, 0);

  // 2-Stage GPU Argmax (4-byte readback!)
  const argmaxOpsSpec = [];
  const arg1Slot = allocStaticSlot([vocab]);
  const arg2Slot = allocStaticSlot([64]);
  argmaxOpsSpec.push({ entry: 'k_argmax_s1', wgX: 64, bindings: [logitsBuf, partValBuf, partIdxBuf, { staticSlot: arg1Slot }] });
  argmaxOpsSpec.push({ entry: 'k_argmax_s2', wgX: 1, bindings: [partValBuf, partIdxBuf, tokOutBuf, { staticSlot: arg2Slot }] });

  // Build & upload static parameter slab once
  const staticArrayBuf = new ArrayBuffer(Math.max(1, staticEntries.length) * PARAM_STRIDE);
  const staticI32 = new Int32Array(staticArrayBuf);
  const staticF32 = new Float32Array(staticArrayBuf);
  for (let i = 0; i < staticEntries.length; i++) {
    writeParamSlot(staticI32, staticF32, i, staticEntries[i].ints, staticEntries[i].floats);
  }
  const staticParamBuf = gpu.makeBuffer(new Uint8Array(staticArrayBuf), GPUBufferUsage.UNIFORM);
  buffers.push(staticParamBuf);

  function bakeOp(spec) {
    const pipeline = gpu.getPipeline(spec.entry);
    const resolved = spec.bindings.map((b) => {
      if (b && typeof b.staticSlot === 'number') {
        return { buffer: staticParamBuf, offset: b.staticSlot * PARAM_STRIDE, size: 48 };
      }
      if (b && typeof b.dynSlot === 'number') {
        return { buffer: dynParamBuf, offset: b.dynSlot * PARAM_STRIDE, size: 48 };
      }
      return b;
    });
    return {
      pipeline,
      bg: gpu.createBindGroup(spec.entry, resolved),
      wgX: spec.wgX,
    };
  }

  const embedOp = bakeOp({
    entry: embEntry,
    wgX: Math.ceil(dModel / 64),
    bindings: [embT.chunks[0].buf, xBuf, { dynSlot: 0 }],
  });
  const layerOps = layerOpsSpec.map(bakeOp);
  const logitsOps = logitsOpsSpec.map(bakeOp);
  const argmaxOps = argmaxOpsSpec.map(bakeOp);

  const valErr = await device.popErrorScope();
  const oomErr = await device.popErrorScope();
  if (valErr || oomErr || gpuLost) {
    for (const b of buffers) { try { b.destroy(); } catch {} }
    try { device.destroy(); } catch {}
    throw new Error(valErr?.message || oomErr?.message || gpuErrorMsg || 'WebGPU initialization failed');
  }

  let validatedFirstRun = false;

  async function forwardToken(tokId, pos, wantLogits, greedy, tempMilli, topK, topPMilli, seed) {
    if (gpuLost) throw new Error(gpuErrorMsg || 'WebGPU device lost');
    // Update only the dynamic ints (tokId, pos, seq_len) in our 16 KB slab
    dynI32[0] = tokId;
    for (let l = 0; l < nLayers; l++) {
      dynI32[((1 + l * 2) * PARAM_STRIDE) >> 2] = pos;
      dynI32[((2 + l * 2) * PARAM_STRIDE) >> 2] = pos + 1;
    }
    device.queue.writeBuffer(dynParamBuf, 0, dynArrayBuf);

    if (!validatedFirstRun) device.pushErrorScope('validation');
    const enc = device.createCommandEncoder();
    const pass = enc.beginComputePass();

    pass.setPipeline(embedOp.pipeline);
    pass.setBindGroup(0, embedOp.bg);
    pass.dispatchWorkgroups(embedOp.wgX);

    for (let i = 0; i < layerOps.length; i++) {
      const op = layerOps[i];
      pass.setPipeline(op.pipeline);
      pass.setBindGroup(0, op.bg);
      pass.dispatchWorkgroups(op.wgX);
    }

    if (wantLogits) {
      for (let i = 0; i < logitsOps.length; i++) {
        const op = logitsOps[i];
        pass.setPipeline(op.pipeline);
        pass.setBindGroup(0, op.bg);
        pass.dispatchWorkgroups(op.wgX);
      }
      if (greedy) {
        for (let i = 0; i < argmaxOps.length; i++) {
          const op = argmaxOps[i];
          pass.setPipeline(op.pipeline);
          pass.setBindGroup(0, op.bg);
          pass.dispatchWorkgroups(op.wgX);
        }
      }
    }
    pass.end();

    if (wantLogits) {
      if (greedy) {
        enc.copyBufferToBuffer(tokOutBuf, 0, tokStageBuf, 0, 4);
      } else {
        enc.copyBufferToBuffer(logitsBuf, 0, logitsStageBuf, 0, vocab * 4);
      }
    }
    device.queue.submit([enc.finish()]);

    if (!validatedFirstRun) {
      validatedFirstRun = true;
      const runErr = await device.popErrorScope();
      if (runErr) throw new Error(`WebGPU validation failed: ${runErr.message}`);
    }

    if (!wantLogits) return -1;

    if (greedy) {
      await tokStageBuf.mapAsync(GPUMapMode.READ);
      const nextTok = new Int32Array(tokStageBuf.getMappedRange(), 0, 1)[0];
      tokStageBuf.unmap();
      return nextTok;
    }

    await logitsStageBuf.mapAsync(GPUMapMode.READ);
    const logitsCopy = new Float32Array(logitsStageBuf.getMappedRange().slice(0));
    logitsStageBuf.unmap();
    return engine.sample_next_token(logitsCopy, vocab, tempMilli, topK, topPMilli, seed);
  }

  return {
    device,
    buffers,
    totalWeightBytes,
    forwardToken,
  };
}

function buildCpuBackend(eng, meta, bytes) {
  const tMap = new Map();
  const handles = [];
  let totalWeightBytes = 0;

  for (const t of meta.tensors) {
    const start = meta.data_start + t.rel_off;
    const slice = bytes.subarray(start, start + t.bytes);
    totalWeightBytes += t.bytes;
    const h = eng.writeBytes(slice);
    tMap.set(t.name, { ...t, h });
    handles.push(h);
  }

  const dModel = meta.d_model;
  const dFf = meta.d_ff;
  const nLayers = meta.n_layers;
  const nHeads = meta.n_heads;
  const nKv = meta.n_kv;
  const hd = meta.head_dim;
  const vocab = meta.vocab_size;
  const rmsEps = u32ToF32(meta.rms_eps_u32);
  const ropeTheta = u32ToF32(meta.rope_theta_u32);
  const isNeox = meta.arch === 'qwen2' ? 1 : 0;

  const kHandles = Array.from({ length: nLayers }, () => {
    const h = eng.writeF32List(new Float32Array(nKv * MAX_CTX * hd));
    handles.push(h);
    return h;
  });
  const vHandles = Array.from({ length: nLayers }, () => {
    const h = eng.writeF32List(new Float32Array(nKv * MAX_CTX * hd));
    handles.push(h);
    return h;
  });

  const embT = tMap.get('token_embd.weight');
  const outNormT = tMap.get('output_norm.weight');
  const lmHeadT = tMap.get('output.weight') || embT;
  if (!embT || !outNormT) throw new Error('GGUF missing required embedding/norm weights');

  function gemv(tInfo, xVec) {
    if (tInfo.ty === 2) return eng.cpu_q4_0_gemv(tInfo.h, xVec, tInfo.d1, tInfo.d0);
    if (tInfo.ty === 3) return eng.cpu_q4_1_gemv(tInfo.h, xVec, tInfo.d1, tInfo.d0);
    if (tInfo.ty === 8) return eng.cpu_q8_0_gemv(tInfo.h, xVec, tInfo.d1, tInfo.d0);
    throw new Error(`Unsupported quantization type ${tInfo.ty} for ${tInfo.name}`);
  }

  async function forwardToken(tokId, pos, wantLogits, greedy, tempMilli, topK, topPMilli, seed) {
    let x = embT.ty === 2
      ? eng.cpu_embed_q4_0(embT.h, tokId, dModel)
      : eng.cpu_embed_q8_0(embT.h, tokId, dModel);

    const kvTotal = nKv * MAX_CTX * hd;
    for (let l = 0; l < nLayers; l++) {
      const p = `blk.${l}.`;
      const xn = eng.cpu_rmsnorm(x, tMap.get(p + 'attn_norm.weight').h, dModel, rmsEps);
      let q = gemv(tMap.get(p + 'attn_q.weight'), xn);
      let k = gemv(tMap.get(p + 'attn_k.weight'), xn);
      let v = gemv(tMap.get(p + 'attn_v.weight'), xn);
      if (tMap.has(p + 'attn_q.bias')) q = eng.cpu_add_f32_bytes(q, tMap.get(p + 'attn_q.bias').h, q.length);
      if (tMap.has(p + 'attn_k.bias')) k = eng.cpu_add_f32_bytes(k, tMap.get(p + 'attn_k.bias').h, k.length);
      if (tMap.has(p + 'attn_v.bias')) v = eng.cpu_add_f32_bytes(v, tMap.get(p + 'attn_v.bias').h, v.length);

      q = eng.cpu_rope(q, pos, nHeads, hd, isNeox, ropeTheta);
      k = eng.cpu_rope(k, pos, nKv, hd, isNeox, ropeTheta);

      // Zero-copy write directly into pinned Wasm linear-memory KV buffers
      const kPtr = eng.exports.taut_wasm_text_ptr(kHandles[l]);
      const vPtr = eng.exports.taut_wasm_text_ptr(vHandles[l]);
      const kView = new Float32Array(eng.exports.memory.buffer, kPtr, kvTotal);
      const vView = new Float32Array(eng.exports.memory.buffer, vPtr, kvTotal);
      for (let kh = 0; kh < nKv; kh++) {
        const dst = kh * MAX_CTX * hd + pos * hd;
        const src = kh * hd;
        kView.set(k.subarray(src, src + hd), dst);
        vView.set(v.subarray(src, src + hd), dst);
      }

      const attn = eng.cpu_gqa_attn(q, kHandles[l], vHandles[l], pos + 1, nHeads, nKv, hd, MAX_CTX);
      const o = gemv(tMap.get(p + 'attn_output.weight'), attn);
      x = eng.cpu_add_vec(x, o, dModel);

      const fn = eng.cpu_rmsnorm(x, tMap.get(p + 'ffn_norm.weight').h, dModel, rmsEps);
      const gate = gemv(tMap.get(p + 'ffn_gate.weight'), fn);
      const up = gemv(tMap.get(p + 'ffn_up.weight'), fn);
      const swi = eng.cpu_swiglu(gate, up, dFf);
      const down = gemv(tMap.get(p + 'ffn_down.weight'), swi);
      x = eng.cpu_add_vec(x, down, dModel);
    }

    // Yield via MessageChannel (zero timer throttling) so Stop messages remain instant
    await yieldToEventLoop();
    if (!wantLogits) return -1;

    const xn = eng.cpu_rmsnorm(x, outNormT.h, dModel, rmsEps);
    const logits = gemv(lmHeadT, xn);
    return eng.sample_next_token(logits, vocab, greedy ? 0 : tempMilli, topK, topPMilli, seed);
  }

  return { handles, totalWeightBytes, forwardToken };
}

function buildChatMlPrompt(messages, systemPrompt) {
  let out = `<|im_start|>system\n${systemPrompt}<|im_end|>\n`;
  for (const m of messages) {
    out += `<|im_start|>${m.role}\n${m.content}<|im_end|>\n`;
  }
  out += '<|im_start|>assistant\n';
  return out;
}

async function handleLoad({ modelId, devicePref, mirrorHost, localBytes, localName }) {
  const t0 = performance.now();
  const eng = await ensureWasmEngine();

  // Release any previous model cleanly and verify Perceus RC returns to 0
  disposeSession(activeSession);
  activeSession = null;

  const model = localBytes
    ? {
        id: `local:${localName || 'model.gguf'}`,
        name: localName || 'Local GGUF Model',
        file: localName || 'model.gguf',
        systemPrompt: 'You are a concise, helpful AI assistant running locally via Taut WebGPU & Wasm32.',
      }
    : MODELS[modelId];
  if (!model) throw new Error(`Unknown model id: ${modelId}`);

  const bytes = localBytes ? new Uint8Array(localBytes) : await fetchOrLoadCachedGguf(model, mirrorHost);

  self.postMessage({ type: 'progress', phase: 'parse', label: 'Parsing GGUF header & loading BPE in Taut Wasm32...', pct: 87 });
  const { meta, hdrSlice } = parseGgufWithFallback(eng, bytes);
  const tokHandle = eng.bpe_load(hdrSlice);
  const vocabSize = eng.bpe_vocab_size(tokHandle);

  // Discover ChatML stop tokens from the loaded BPE table
  const stopTokens = new Set([meta.eos_id]);
  for (const sp of ['<|im_end|>', '<|endoftext|>']) {
    const csv = eng.bpe_encode_csv(tokHandle, sp);
    if (csv && !csv.includes(',')) stopTokens.add(Number(csv));
  }

  let backend = 'cpu';
  let gpu = null;
  let cpu = null;
  let fallbackReason = '';

  const wantGpu = devicePref === 'webgpu' || devicePref === 'auto';
  if (wantGpu) {
    self.postMessage({ type: 'progress', phase: 'gpu', label: 'Uploading quantized weights to Taut WebGPU buffers...', pct: 92 });
    try {
      gpu = await buildWebGpuBackend(meta, bytes);
      backend = 'webgpu';
    } catch (err) {
      if (devicePref === 'webgpu') {
        eng.freeHandle(tokHandle);
        throw new Error(`WebGPU initialization failed: ${err.message}`);
      }
      fallbackReason = err.message || 'WebGPU unavailable';
    }
  }

  if (!gpu) {
    self.postMessage({ type: 'progress', phase: 'cpu', label: 'Pinning quantized weights into Taut Wasm32 SIMD heap...', pct: 92 });
    cpu = buildCpuBackend(eng, meta, bytes);
    backend = 'cpu';
  }

  activeSession = {
    modelId: model.id,
    modelName: model.name,
    systemPrompt: model.systemPrompt,
    backend,
    meta,
    tokHandle,
    vocabSize,
    stopTokens,
    gpu,
    cpu,
    totalWeightBytes: gpu ? gpu.totalWeightBytes : cpu.totalWeightBytes,
  };

  const loadMs = performance.now() - t0;
  const cacheStatus = await inspectCache();
  self.postMessage({
    type: 'loaded',
    modelId: model.id,
    modelName: model.name,
    backend,
    fallbackReason,
    loadMs,
    wasmSizeBytes,
    totalWeightBytes: activeSession.totalWeightBytes,
    liveObjects: eng.liveObjects(),
    heapBytes: eng.heapBytes(),
    cacheStatus,
    meta: {
      arch: meta.arch,
      n_layers: meta.n_layers,
      d_model: meta.d_model,
      d_ff: meta.d_ff,
      n_heads: meta.n_heads,
      n_kv: meta.n_kv,
      head_dim: meta.head_dim,
      vocab_size: meta.vocab_size,
      n_tensors: meta.tensors.length,
    },
  });
}

async function handleGenerate({ messages, maxNewTokens, temperature }) {
  if (!activeSession) throw new Error('No model loaded yet.');
  const sess = activeSession;
  const eng = engine;
  stopRequested = false;

  const maxTokens = Math.max(16, Math.min(512, Number(maxNewTokens) || 256));
  const temp = Math.max(0, Math.min(1.5, Number(temperature) || 0));
  const greedy = temp <= 0.01;
  const tempMilli = Math.round(temp * 1000);

  // Trim oldest conversation turns if needed so prompt + generation fits MAX_CTX
  let turns = messages.slice();
  let promptIds = [];
  while (turns.length > 0) {
    const promptStr = buildChatMlPrompt(turns, sess.systemPrompt);
    const csv = eng.bpe_encode_csv(sess.tokHandle, promptStr);
    promptIds = csv ? csv.split(',').map(Number) : [];
    if (promptIds.length + Math.min(maxTokens, 128) < MAX_CTX || turns.length <= 1) break;
    turns = turns.slice(2);
  }
  if (promptIds.length >= MAX_CTX - 4) {
    promptIds = promptIds.slice(promptIds.length - (MAX_CTX - 64));
  }

  const forward = sess.backend === 'webgpu' ? sess.gpu.forwardToken : sess.cpu.forwardToken;
  const tStart = performance.now();
  let nextTok = -1;

  // Prefill prompt tokens
  for (let i = 0; i < promptIds.length; i++) {
    if (stopRequested) break;
    const isLast = i === promptIds.length - 1;
    if (sess.backend === 'cpu' && (i === 0 || (i + 1) % 4 === 0 || isLast)) {
      self.postMessage({ type: 'prefill', done: i + 1, total: promptIds.length });
    }
    nextTok = await forward(promptIds[i], i, isLast, greedy, tempMilli, 40, 900, (Date.now() ^ i) >>> 0);
  }

  const tFirst = performance.now();
  const ttftMs = tFirst - tStart;
  const decoder = new TextDecoder('utf-8', { fatal: false });
  let pos = promptIds.length;
  let generated = 0;
  const tDecodeStart = performance.now();
  let seed = (Date.now() ^ 0x9e3779b9) >>> 0;

  while (!stopRequested && generated < maxTokens && pos < MAX_CTX - 1) {
    if (nextTok < 0 || sess.stopTokens.has(nextTok)) break;

    const rawBytes = eng.bpe_decode_token(sess.tokHandle, nextTok);
    const delta = decoder.decode(rawBytes, { stream: true });
    generated += 1;

    const elapsedSec = Math.max(0.001, (performance.now() - tDecodeStart) / 1000);
    const tps = generated > 1 ? (generated - 1) / elapsedSec : (1000 / Math.max(1, ttftMs));
    const bandwidthGBs = (sess.totalWeightBytes * tps) / 1e9;

    if (delta) {
      self.postMessage({
        type: 'token',
        delta,
        tokens: generated,
        ttftMs,
        tps,
        bandwidthGBs,
        liveObjects: eng.liveObjects(),
      });
    }

    if (generated >= maxTokens || pos >= MAX_CTX - 1 || stopRequested) break;
    seed = (seed + 0x7f4a7c15) >>> 0;
    nextTok = await forward(nextTok, pos, true, greedy, tempMilli, 40, 900, seed);
    pos += 1;
  }

  const tail = decoder.decode();
  const totalDecodeSec = Math.max(0.001, (performance.now() - tDecodeStart) / 1000);
  const finalTps = generated > 1 ? (generated - 1) / totalDecodeSec : generated / Math.max(0.001, ttftMs / 1000);
  const finalBw = (sess.totalWeightBytes * finalTps) / 1e9;

  self.postMessage({
    type: 'done',
    tail,
    stopped: stopRequested,
    tokens: generated,
    promptTokens: promptIds.length,
    ttftMs,
    tps: finalTps,
    bandwidthGBs: finalBw,
    liveObjects: eng.liveObjects(),
    heapBytes: eng.heapBytes(),
  });
}

self.addEventListener('message', async (ev) => {
  const msg = ev.data || {};
  if (msg.type === 'stop') {
    stopRequested = true;
    return;
  }
  if (msg.type === 'init') {
    try {
      const [hw, cacheStatus] = await Promise.all([detectHardware(), inspectCache()]);
      await ensureWasmEngine();
      self.postMessage({
        type: 'ready',
        hw,
        cacheStatus,
        wasmSizeBytes,
        liveObjects: engine.liveObjects(),
      });
    } catch (err) {
      self.postMessage({ type: 'error', message: err?.message || String(err) });
    }
    return;
  }
  if (msg.type === 'clearCache') {
    await clearModelCache(msg.modelId);
    const cacheStatus = await inspectCache();
    self.postMessage({ type: 'cacheStatus', cacheStatus });
    return;
  }
  if (msg.type === 'unload') {
    disposeSession(activeSession);
    activeSession = null;
    self.postMessage({
      type: 'unloaded',
      liveObjects: engine ? engine.liveObjects() : 0,
      heapBytes: engine ? engine.heapBytes() : 0,
    });
    return;
  }

  if (busy) {
    self.postMessage({ type: 'error', message: 'Engine is busy — wait for the current operation to finish.' });
    return;
  }

  busy = true;
  try {
    if (msg.type === 'load') {
      await handleLoad(msg);
    } else if (msg.type === 'generate') {
      await handleGenerate(msg);
    }
  } catch (err) {
    self.postMessage({ type: 'error', message: err?.message || String(err) });
  } finally {
    busy = false;
  }
});
