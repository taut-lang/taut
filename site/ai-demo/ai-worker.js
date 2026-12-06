// Dedicated Module Worker for Taut's 100% Taut-Compiled In-Browser LLM Engine
// Imports ONLY compiler-generated ESM artifacts:
//   - ./taut_ai_engine.mjs + ./taut_ai_engine.wasm (Standalone Wasm32 SIMD Perceus engine)
//   - ./taut_ai_gpu.mjs    (Zero-extension WebGPU WGSL shaders + ESM host with slab/plan/batch API)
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

const _u32f32Buf = new ArrayBuffer(4);
const _u32View = new Uint32Array(_u32f32Buf);
const _f32View = new Float32Array(_u32f32Buf);
function u32ToF32(u) {
  _u32View[0] = u >>> 0;
  return _f32View[0];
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
      engine.freeHandle(sess.cpu.modelBox);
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

async function buildWebGpuBackend(meta, bytes) {
  const gpu = await createTautWebGpu();
  const device = gpu.device;
  const buffers = [];
  let gpuLost = false;
  let gpuErrorMsg = '';

  const track = (buf) => { buffers.push(buf); return buf; };
  const alloc = (numElems, extraUsage = 0) => track(gpu.allocStorage(numElems, extraUsage));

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

  for (const t of meta.tensors) {
    const start = meta.data_start + t.rel_off;
    const slice = bytes.subarray(start, start + t.bytes);
    totalWeightBytes += t.bytes;

    if (t.bytes <= maxBind || t.d1 <= 1) {
      const buf = track(gpu.makeBuffer(slice, GPUBufferUsage.STORAGE));
      weightMap.set(t.name, { ...t, chunks: [{ buf, nRows: t.d1, rowOffset: 0 }] });
    } else {
      const rowBytes = Math.round(t.bytes / t.d1);
      const maxRows = Math.max(4, Math.floor(maxBind / rowBytes / 4) * 4);
      const chunks = [];
      for (let r0 = 0; r0 < t.d1; r0 += maxRows) {
        const nRows = Math.min(maxRows, t.d1 - r0);
        const buf = track(gpu.makeBuffer(slice.subarray(r0 * rowBytes, (r0 + nRows) * rowBytes), GPUBufferUsage.STORAGE));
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

  const xBuf = alloc(dModel);
  const xnBuf = alloc(dModel);
  const qBuf = alloc(qDim);
  const kBuf = alloc(kvDim);
  const vBuf = alloc(kvDim);
  const attnBuf = alloc(qDim);
  const gateBuf = alloc(dFf);
  const upBuf = alloc(dFf);
  const logitsBuf = alloc(vocab, GPUBufferUsage.COPY_SRC);
  const partValBuf = alloc(64);
  const partIdxBuf = alloc(64);
  const tokOutBuf = alloc(4, GPUBufferUsage.COPY_SRC);

  const kvLayerFloats = nKv * MAX_CTX * hd;
  const kCacheBuf = alloc(nLayers * kvLayerFloats);
  const vCacheBuf = alloc(nLayers * kvLayerFloats);

  const tokStageBuf = track(device.createBuffer({ size: 16, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST }));
  const logitsStageBuf = track(device.createBuffer({ size: Math.max(16, vocab * 4), usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST }));

  // Compiler-emitted typed `@gpu.struct("std430")` uniform slabs (256B aligned, zero positional indices!)
  const dynSlab = gpu.createUniformSlab(1 + 2 * nLayers, PARAM_STRIDE);
  track(dynSlab.buffer);
  dynSlab.setStruct(0, 'EmbedParams', { tok_id: 0, d_model: dModel });
  for (let l = 0; l < nLayers; l++) {
    const kvOff = l * kvLayerFloats;
    dynSlab.setStruct(1 + l * 2, 'RopeKvParams', {
      pos: 0, n_heads: nHeads, n_kv: nKv, head_dim: hd,
      is_neox: isNeox, kv_offset: kvOff, max_ctx: MAX_CTX, rope_theta: ropeTheta,
    });
    dynSlab.setStruct(2 + l * 2, 'GqaAttnParams', {
      seq_len: 1, n_heads: nHeads, n_kv: nKv, head_dim: hd,
      kv_offset: kvOff, max_ctx: MAX_CTX, scale: invSqrtHd,
    });
  }

  const staticEntries = [];
  const allocUniform = (structName, fields) => {
    const idx = staticEntries.length;
    staticEntries.push({ structName, fields });
    return { __staticSlot: idx, __structName: structName };
  };

  const embT = weightMap.get('token_embd.weight');
  if (!embT) throw new Error('GGUF missing token_embd.weight');
  const embEntry = embT.ty === 2 ? 'k_embed_q4_0' : embT.ty === 8 ? 'k_embed_q8_0' : null;
  if (!embEntry) throw new Error(`Unsupported token_embd.weight type ${embT.ty}`);

  const pushGemv = (list, tInfo, inBuf, outBuf, addOut) => {
    const entry = gemvEntryForType(tInfo.ty, tInfo.name);
    for (const ch of tInfo.chunks) {
      list.push({
        entry,
        wgX: Math.ceil(ch.nRows / 4),
        bindings: [ch.buf, inBuf, outBuf, allocUniform('GemvParams', {
          n_rows: ch.nRows, k_dim: tInfo.d0, add_residual: addOut, out_offset: ch.rowOffset,
        })],
      });
    }
  };

  const layerOpsSpec = [];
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

    layerOpsSpec.push({ entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, attnNorm.chunks[0].buf, xnBuf, allocUniform('RmsNormParams', { d_model: dModel, eps: rmsEps })] });
    pushGemv(layerOpsSpec, wQ, xnBuf, qBuf, 0);
    if (weightMap.has(p + 'attn_q.bias')) {
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(qDim / 64), bindings: [qBuf, weightMap.get(p + 'attn_q.bias').chunks[0].buf, allocUniform('VecParams', { count: qDim })] });
    }
    pushGemv(layerOpsSpec, wK, xnBuf, kBuf, 0);
    if (weightMap.has(p + 'attn_k.bias')) {
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(kvDim / 64), bindings: [kBuf, weightMap.get(p + 'attn_k.bias').chunks[0].buf, allocUniform('VecParams', { count: kvDim })] });
    }
    pushGemv(layerOpsSpec, wV, xnBuf, vBuf, 0);
    if (weightMap.has(p + 'attn_v.bias')) {
      layerOpsSpec.push({ entry: 'k_add_vec', wgX: Math.ceil(kvDim / 64), bindings: [vBuf, weightMap.get(p + 'attn_v.bias').chunks[0].buf, allocUniform('VecParams', { count: kvDim })] });
    }

    layerOpsSpec.push({
      entry: 'k_rope_kv',
      wgX: Math.ceil((nHeads * (hd >> 1)) / 64),
      bindings: [qBuf, kBuf, vBuf, kCacheBuf, vCacheBuf, dynSlab.binding(1 + l * 2, 'RopeKvParams')],
    });
    layerOpsSpec.push({
      entry: 'k_gqa_attn',
      wgX: nHeads,
      bindings: [qBuf, kCacheBuf, vCacheBuf, attnBuf, dynSlab.binding(2 + l * 2, 'GqaAttnParams')],
    });
    pushGemv(layerOpsSpec, wO, attnBuf, xBuf, 1);

    layerOpsSpec.push({ entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, ffnNorm.chunks[0].buf, xnBuf, allocUniform('RmsNormParams', { d_model: dModel, eps: rmsEps })] });
    pushGemv(layerOpsSpec, wGate, xnBuf, gateBuf, 0);
    pushGemv(layerOpsSpec, wUp, xnBuf, upBuf, 0);
    layerOpsSpec.push({ entry: 'k_swiglu', wgX: Math.ceil(dFf / 64), bindings: [gateBuf, upBuf, allocUniform('VecParams', { count: dFf })] });
    pushGemv(layerOpsSpec, wDown, gateBuf, xBuf, 1);
  }

  const outNorm = weightMap.get('output_norm.weight');
  const lmHead = weightMap.get('output.weight') || embT;
  const logitsOpsSpec = [
    { entry: 'k_rmsnorm', wgX: 1, bindings: [xBuf, outNorm.chunks[0].buf, xnBuf, allocUniform('RmsNormParams', { d_model: dModel, eps: rmsEps })] },
  ];
  pushGemv(logitsOpsSpec, lmHead, xnBuf, logitsBuf, 0);

  const argmaxOpsSpec = [
    { entry: 'k_argmax_s1', wgX: 64, bindings: [logitsBuf, partValBuf, partIdxBuf, allocUniform('VecParams', { count: vocab })] },
    { entry: 'k_argmax_s2', wgX: 1, bindings: [partValBuf, partIdxBuf, tokOutBuf, allocUniform('VecParams', { count: 64 })] },
  ];

  const staticSlab = gpu.createUniformSlab(staticEntries.length, PARAM_STRIDE);
  track(staticSlab.buffer);
  for (let i = 0; i < staticEntries.length; i++) {
    staticSlab.setStruct(i, staticEntries[i].structName, staticEntries[i].fields);
  }
  staticSlab.upload();

  const resolveBindings = (ops) =>
    ops.map((op) => ({
      ...op,
      bindings: op.bindings.map((b) =>
        b && typeof b.__staticSlot === 'number' ? staticSlab.binding(b.__staticSlot, b.__structName) : b
      ),
    }));

  const embedPlan = gpu.bakePlan([
    { entry: embEntry, wgX: Math.ceil(dModel / 64), bindings: [embT.chunks[0].buf, xBuf, dynSlab.binding(0, 'EmbedParams')] },
  ]);
  const layerPlan = gpu.bakePlan(resolveBindings(layerOpsSpec));
  const logitsPlan = gpu.bakePlan(resolveBindings(logitsOpsSpec));
  const argmaxPlan = gpu.bakePlan(resolveBindings(argmaxOpsSpec));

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

    dynSlab.setField(0, 'EmbedParams', 'tok_id', tokId);
    for (let l = 0; l < nLayers; l++) {
      dynSlab.setField(1 + l * 2, 'RopeKvParams', 'pos', pos);
      dynSlab.setField(2 + l * 2, 'GqaAttnParams', 'seq_len', pos + 1);
    }
    dynSlab.upload();

    if (!validatedFirstRun) device.pushErrorScope('validation');
    const batch = gpu.beginBatch();
    batch.runPlan(embedPlan);
    batch.runPlan(layerPlan);
    if (wantLogits) {
      batch.runPlan(logitsPlan);
      if (greedy) {
        batch.runPlan(argmaxPlan);
        batch.copyBufferToBuffer(tokOutBuf, 0, tokStageBuf, 0, 4);
      } else {
        batch.copyBufferToBuffer(logitsBuf, 0, logitsStageBuf, 0, vocab * 4);
      }
    }
    batch.submit();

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

  return { device, buffers, totalWeightBytes, forwardToken };
}

const LAYER_WEIGHT_SLOTS = [
  ['attn_norm.weight', 0],
  ['attn_q.weight', 1],
  ['attn_k.weight', 2],
  ['attn_v.weight', 3],
  ['attn_output.weight', 4],
  ['ffn_norm.weight', 5],
  ['ffn_gate.weight', 6],
  ['ffn_up.weight', 7],
  ['ffn_down.weight', 8],
  ['attn_q.bias', 9],
  ['attn_k.bias', 10],
  ['attn_v.bias', 11],
];

// Full N-layer Transformer runs inside Taut Wasm32 SIMD (`CpuModel`) via 1 JS <-> Wasm call/token!
function buildCpuBackend(eng, meta, bytes) {
  const isNeox = meta.arch === 'qwen2' ? 1 : 0;
  const modelBox = eng.boxHandle(
    eng.cpu_model_create(
      meta.n_layers,
      meta.d_model,
      meta.d_ff,
      meta.n_heads,
      meta.n_kv,
      meta.head_dim,
      meta.vocab_size,
      MAX_CTX,
      isNeox,
      meta.rms_eps_u32 >>> 0,
      meta.rope_theta_u32 >>> 0,
    ),
  );

  const tMap = new Map();
  let totalWeightBytes = 0;
  for (const t of meta.tensors) {
    tMap.set(t.name, t);
    totalWeightBytes += t.bytes;
  }
  const sliceOf = (t) => bytes.subarray(meta.data_start + t.rel_off, meta.data_start + t.rel_off + t.bytes);

  const embT = tMap.get('token_embd.weight');
  const outNormT = tMap.get('output_norm.weight');
  if (!embT || !outNormT) {
    eng.freeHandle(modelBox);
    throw new Error('GGUF missing required embedding/norm weights');
  }

  eng.cpu_model_set_global(modelBox, 0, sliceOf(embT), embT.ty);
  eng.cpu_model_set_global(modelBox, 1, sliceOf(outNormT), outNormT.ty);
  if (tMap.has('output.weight')) {
    const lmT = tMap.get('output.weight');
    eng.cpu_model_set_global(modelBox, 2, sliceOf(lmT), lmT.ty);
  }

  for (let l = 0; l < meta.n_layers; l++) {
    const prefix = `blk.${l}.`;
    for (const [suffix, slot] of LAYER_WEIGHT_SLOTS) {
      const t = tMap.get(prefix + suffix);
      if (t) {
        eng.cpu_model_set_layer(modelBox, l, slot, sliceOf(t), t.ty);
      } else if (slot <= 8) {
        eng.freeHandle(modelBox);
        throw new Error(`Missing required layer-${l} weight: ${prefix}${suffix}`);
      }
    }
  }

  async function forwardToken(tokId, pos, wantLogits, greedy, tempMilli, topK, topPMilli, seed) {
    const nextTok = eng.cpu_model_forward_token(
      modelBox,
      tokId,
      pos,
      wantLogits ? 1 : 0,
      greedy ? 0 : tempMilli,
      topK,
      topPMilli,
      seed,
    );
    // Yield via MessageChannel (zero timer throttling) so Stop messages remain instant
    await yieldToEventLoop();
    return nextTok;
  }

  return { modelBox, totalWeightBytes, forwardToken };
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

  self.postMessage({ type: 'progress', phase: 'parse', label: 'Parsing GGUF header & loading flat-pool BPE in Taut Wasm32...', pct: 87 });
  const { meta, hdrSlice } = parseGgufWithFallback(eng, bytes);
  const tokHandle = eng.bpe_load(hdrSlice);
  const vocabSize = eng.bpe_vocab_size(tokHandle);

  const stopTokens = new Set([meta.eos_id]);
  for (const sp of ['<|im_end|>', '<|endoftext|>']) {
    const ids = eng.bpe_encode(tokHandle, sp);
    if (ids.length === 1) stopTokens.add(ids[0]);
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
    self.postMessage({ type: 'progress', phase: 'cpu', label: 'Loading CpuModel into Taut Wasm32 SIMD heap...', pct: 92 });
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
    kvTokens: [], // Exact token IDs currently populated in KV cache positions 0..kvTokens.length-1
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
  let promptIds = new Int32Array(0);
  while (turns.length > 0) {
    const promptStr = buildChatMlPrompt(turns, sess.systemPrompt);
    promptIds = eng.bpe_encode(sess.tokHandle, promptStr);
    if (promptIds.length + Math.min(maxTokens, 128) < MAX_CTX || turns.length <= 1) break;
    turns = turns.slice(2);
  }
  if (promptIds.length >= MAX_CTX - 4) {
    promptIds = promptIds.subarray(promptIds.length - (MAX_CTX - 64));
  }

  // Multi-turn KV Cache Prefix Reuse: keep matching prefix strictly < promptIds.length
  let commonPrefix = 0;
  const maxMatch = Math.min(sess.kvTokens.length, Math.max(0, promptIds.length - 1));
  while (commonPrefix < maxMatch && sess.kvTokens[commonPrefix] === promptIds[commonPrefix]) {
    commonPrefix += 1;
  }
  sess.kvTokens.length = commonPrefix;

  const forward = sess.backend === 'webgpu' ? sess.gpu.forwardToken : sess.cpu.forwardToken;
  const tStart = performance.now();
  let nextTok = -1;

  // Prefill ONLY the uncached suffix of promptIds
  const prefillCount = promptIds.length - commonPrefix;
  for (let i = commonPrefix; i < promptIds.length; i++) {
    if (stopRequested) break;
    const isLast = i === promptIds.length - 1;
    const doneSteps = i - commonPrefix + 1;
    if (sess.backend === 'cpu' && (doneSteps === 1 || doneSteps % 4 === 0 || isLast)) {
      self.postMessage({ type: 'prefill', done: doneSteps, total: prefillCount, reused: commonPrefix });
    }
    nextTok = await forward(promptIds[i], i, isLast, greedy, tempMilli, 40, 900, (Date.now() ^ i) >>> 0);
    sess.kvTokens.push(promptIds[i]);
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
    const fedTok = nextTok;
    nextTok = await forward(fedTok, pos, true, greedy, tempMilli, 40, 900, seed);
    sess.kvTokens.push(fedTok);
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
    reusedPrefixTokens: commonPrefix,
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
    if (activeSession) activeSession.kvTokens = [];
    self.postMessage({ type: 'error', message: err?.message || String(err) });
  } finally {
    busy = false;
  }
});
