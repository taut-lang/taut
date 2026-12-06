// Main-thread UI controller for the 100% Taut-Compiled In-Browser AI Demo.
// Communicates with ./ai-worker.js (which runs ./taut_ai_engine.wasm + ./taut_ai_gpu.mjs).
// Zero external ML dependencies (no ONNX Runtime, no Transformers.js).

const MODEL_LABELS = {
  'qwen2.5-0.5b': 'Qwen2.5-0.5B-Instruct (Q4_0 · 409 MiB · 中文 & English · Recommended)',
  'smollm2-135m': 'SmolLM2-135M-Instruct (Q4_0 · 88 MiB · Instant Load · WebGPU & CPU)',
  'smollm2-360m': 'SmolLM2-360M-Instruct (Q8_0 · 369 MiB · Pure 8-bit · English)',
};

const MODEL_NOTES = {
  'qwen2.5-0.5b': '24-layer Qwen2.5 (NeoX RoPE + QKV bias + Q4_0/Q8_0, 151,936 flat-pool BPE vocab + multi-turn KV prefix reuse). Compiled directly from Pure Taut to standalone Wasm32 SIMD + zero-extension WebGPU WGSL.',
  'smollm2-135m': '30-layer SmolLM2 (88 MiB, Q4_0/Q4_1/Q8_0). Downloads in seconds and runs briskly on both Taut WebGPU and Taut Wasm32 SIMD CPU.',
  'smollm2-360m': '32-layer SmolLM2 (369 MiB, 100% 8-bit Q8_0 weights). Tests Taut’s coalesced Q8_0 GEMV and tied Q8_0 embeddings.',
};

const $ = (id) => document.getElementById(id);

const els = {
  hwBadge: $('ai-hw-badge'),
  statusBadge: $('ai-status-badge'),
  modelSelect: $('ai-model-select'),
  cacheBadge: $('ai-cache-badge'),
  clearCacheBtn: $('ai-clear-cache-btn'),
  deviceSelect: $('ai-device-select'),
  mirrorSelect: $('ai-mirror-select'),
  maxTokens: $('ai-max-tokens'),
  maxTokensVal: $('ai-max-tokens-val'),
  tempSlider: $('ai-temp'),
  tempVal: $('ai-temp-val'),
  loadBtn: $('ai-load-btn'),
  clearBtn: $('ai-clear-btn'),
  localFile: $('ai-local-file'),
  localName: $('ai-local-name'),
  progressWrap: $('ai-progress-wrap'),
  progressFile: $('ai-progress-file'),
  progressPct: $('ai-progress-pct'),
  progressBar: $('ai-progress-bar'),
  ttft: $('ai-ttft'),
  tps: $('ai-tps'),
  bw: $('ai-bw'),
  rc: $('ai-rc'),
  modelNote: $('ai-model-note'),
  chatLog: $('ai-chat-log'),
  chatForm: $('ai-chat-form'),
  promptInput: $('ai-prompt-input'),
  sendBtn: $('ai-send-btn'),
  stopBtn: $('ai-stop-btn'),
  // Proof strip
  proofWasm: $('proof-wasm'),
  proofWgsl: $('proof-wgsl'),
  proofProofs: $('proof-proofs'),
  proofRc: $('proof-rc'),
  // Inspector
  inspectorVersion: $('ai-inspector-version'),
  codeKernelsTaut: $('code-kernels-taut'),
  codeKernelsWgsl: $('code-kernels-wgsl'),
  codeEngineTaut: $('code-engine-taut'),
  metaKernelsTaut: $('meta-kernels-taut'),
  metaKernelsWgsl: $('meta-kernels-wgsl'),
  metaEngineTaut: $('meta-engine-taut'),
};

const state = {
  worker: null,
  hw: null,
  cacheStatus: {},
  loadedModelId: null,
  loadedBackend: null,
  loadedDevicePref: null,
  preferLocal: false,
  baselineLiveObjects: 0,
  isLoading: false,
  isGenerating: false,
  pendingPrompt: null,
  history: [],
  activeAssistantBody: null,
  activeAssistantText: '',
};

function setStatus(text, tone = 'neutral') {
  els.statusBadge.textContent = text;
  els.statusBadge.className = `badge badge-${tone}`;
}

function setProgress(visible, label = '', pct = 0) {
  els.progressWrap.hidden = !visible;
  if (visible) {
    els.progressFile.textContent = label;
    const clamped = Math.max(0, Math.min(100, Math.round(pct)));
    els.progressPct.textContent = `${clamped}%`;
    els.progressBar.style.width = `${clamped}%`;
  }
}

function appendMessage(role, text) {
  const box = document.createElement('div');
  box.className = `ai-msg ai-msg-${role}`;
  if (role === 'user' || role === 'assistant') {
    const label = document.createElement('span');
    label.className = 'ai-msg-role';
    label.textContent = role === 'user' ? 'You' : (state.loadedBackend === 'webgpu' ? 'Taut · WebGPU WGSL' : 'Taut · Wasm32 SIMD');
    box.appendChild(label);
  }
  const body = document.createElement('span');
  body.textContent = text;
  box.appendChild(body);
  els.chatLog.appendChild(box);
  els.chatLog.scrollTop = els.chatLog.scrollHeight;
  return body;
}

function updateControls() {
  const locked = state.isLoading || state.isGenerating;
  els.modelSelect.disabled = locked;
  els.deviceSelect.disabled = locked;
  els.mirrorSelect.disabled = locked;
  els.maxTokens.disabled = locked;
  els.tempSlider.disabled = locked;
  els.loadBtn.disabled = locked;
  els.clearBtn.disabled = locked;
  els.clearCacheBtn.disabled = locked;
  els.localFile.disabled = locked;

  document.querySelectorAll('.ai-prompts .chip').forEach((chip) => {
    chip.disabled = locked;
  });

  els.stopBtn.hidden = !state.isGenerating;
  els.sendBtn.disabled = locked;

  const selModel = els.modelSelect.value;
  const selDev = els.deviceSelect.value;
  const readyForSelection =
    state.loadedModelId !== null &&
    ((state.preferLocal && state.loadedModelId.startsWith('local:')) ||
      (!state.preferLocal && state.loadedModelId === selModel && state.loadedDevicePref === selDev));

  if (state.isLoading) {
    els.loadBtn.textContent = 'Loading...';
    els.sendBtn.textContent = 'Loading...';
  } else if (state.isGenerating) {
    els.loadBtn.textContent = 'Running...';
    els.sendBtn.textContent = 'Generating...';
  } else if (readyForSelection) {
    els.loadBtn.textContent = 'Reload Model';
    els.sendBtn.textContent = 'Send';
  } else {
    els.loadBtn.textContent = 'Load Model';
    els.sendBtn.textContent = 'Load & Send';
  }
}

function renderCacheUi() {
  const sel = els.modelSelect.value;
  for (const opt of els.modelSelect.options) {
    const info = state.cacheStatus[opt.value];
    const base = MODEL_LABELS[opt.value] || opt.value;
    opt.textContent = info?.cached ? `✓ [Cached] ${base}` : `○ ${base}`;
  }
  const info = state.cacheStatus[sel];
  if (info?.cached) {
    const mib = (info.bytes / 1048576).toFixed(0);
    els.cacheBadge.textContent = `✓ Cached locally (${mib} MiB)`;
    els.cacheBadge.className = 'badge badge-ok';
    els.clearCacheBtn.hidden = false;
  } else {
    els.cacheBadge.textContent = 'Not cached yet (fetches once)';
    els.cacheBadge.className = 'badge badge-neutral';
    els.clearCacheBtn.hidden = true;
  }
  els.modelNote.textContent = MODEL_NOTES[sel] || '';
  updateControls();
}

function formatTempLabel(val) {
  const n = Number(val);
  return n <= 0.01 ? '0.0 (Greedy · 4B GPU Argmax)' : `${n.toFixed(1)} (Taut Wasm Top-K/P)`;
}

function startLoad(opts = {}) {
  if (state.isLoading || state.isGenerating) return;
  state.isLoading = true;
  const modelId = opts.localBytes ? null : (opts.modelId || els.modelSelect.value);
  const devicePref = els.deviceSelect.value;
  const mirrorHost = els.mirrorSelect.value;
  state.loadedDevicePref = devicePref;

  setStatus('Loading...', 'warn');
  setProgress(true, opts.localName ? `Parsing ${opts.localName}...` : 'Preparing Taut engine...', 5);
  updateControls();

  const payload = {
    type: 'load',
    modelId,
    devicePref,
    mirrorHost,
    localBytes: opts.localBytes || null,
    localName: opts.localName || null,
  };
  if (opts.localBytes) {
    state.worker.postMessage(payload, [opts.localBytes]);
  } else {
    state.worker.postMessage(payload);
  }
}

function sendPrompt(text) {
  const prompt = text.trim();
  if (!prompt || state.isLoading || state.isGenerating) return;

  const selModel = els.modelSelect.value;
  const selDev = els.deviceSelect.value;
  const needsLoad =
    !state.loadedModelId ||
    (state.preferLocal
      ? !state.loadedModelId.startsWith('local:')
      : state.loadedModelId !== selModel || state.loadedDevicePref !== selDev);

  if (needsLoad) {
    state.pendingPrompt = prompt;
    els.promptInput.value = '';
    startLoad();
    return;
  }

  els.promptInput.value = '';
  state.history.push({ role: 'user', content: prompt });
  appendMessage('user', prompt);

  state.activeAssistantText = '';
  state.activeAssistantBody = appendMessage('assistant', '');
  state.isGenerating = true;
  setStatus('Generating...', 'info');
  updateControls();

  state.worker.postMessage({
    type: 'generate',
    messages: state.history,
    maxNewTokens: Number(els.maxTokens.value) || 256,
    temperature: Number(els.tempSlider.value) || 0,
  });
}

function initWorker() {
  const worker = new Worker(new URL('./ai-worker.js', import.meta.url), { type: 'module' });
  state.worker = worker;

  worker.addEventListener('message', (ev) => {
    const msg = ev.data || {};
    if (msg.type === 'ready') {
      state.hw = msg.hw;
      state.cacheStatus = msg.cacheStatus || {};
      if (msg.hw?.hasWebGpu) {
        const limitLabel = msg.hw.maxStorageMB ? ` · ${msg.hw.maxStorageMB} MiB buf` : '';
        els.hwBadge.textContent = `WebGPU + Wasm SIMD${limitLabel}`;
        els.hwBadge.className = 'badge badge-ok';
      } else if (msg.hw?.hasWasmSimd) {
        els.hwBadge.textContent = 'Wasm32 SIMD CPU';
        els.hwBadge.className = 'badge badge-info';
      } else {
        els.hwBadge.textContent = 'Wasm32 CPU';
        els.hwBadge.className = 'badge badge-neutral';
      }
      if (els.proofRc) {
        els.proofRc.textContent = `${msg.liveObjects} live`;
      }
      renderCacheUi();
      return;
    }

    if (msg.type === 'cacheStatus') {
      state.cacheStatus = msg.cacheStatus || {};
      renderCacheUi();
      return;
    }

    if (msg.type === 'progress') {
      setProgress(true, msg.label, msg.pct);
      return;
    }

    if (msg.type === 'loaded') {
      state.isLoading = false;
      if (state.loadedModelId && state.loadedModelId !== msg.modelId) {
        state.history = [];
      }
      state.loadedModelId = msg.modelId;
      state.loadedBackend = msg.backend;
      state.baselineLiveObjects = msg.liveObjects;
      state.cacheStatus = msg.cacheStatus || state.cacheStatus;
      setProgress(false);

      const backendLabel = msg.backend === 'webgpu' ? 'Taut WebGPU WGSL' : 'Taut Wasm32 SIMD';
      setStatus(`Ready · ${backendLabel}`, 'ok');
      els.rc.textContent = 'Δ0 (0 leaked)';
      if (els.proofRc) els.proofRc.textContent = '0 leaked';

      const m = msg.meta;
      const weightMiB = (msg.totalWeightBytes / 1048576).toFixed(1);
      const fbNote = msg.fallbackReason ? ` (WebGPU fallback: ${msg.fallbackReason})` : '';
      appendMessage(
        'sys',
        `Loaded ${msg.modelName} on ${backendLabel} in ${(msg.loadMs / 1000).toFixed(2)}s — ${m.arch}, ${m.n_layers}L, d=${m.d_model}, ${m.n_heads}/${m.n_kv} GQA heads, ${m.vocab_size.toLocaleString()} vocab, ${weightMiB} MiB weights.${fbNote}`,
      );
      renderCacheUi();

      if (state.pendingPrompt) {
        const nextPrompt = state.pendingPrompt;
        state.pendingPrompt = null;
        sendPrompt(nextPrompt);
      }
      return;
    }

    if (msg.type === 'prefill') {
      const reuseNote = msg.reused > 0 ? ` (${msg.reused} KV cached)` : '';
      setStatus(`Prefilling ${msg.done}/${msg.total}${reuseNote}...`, 'info');
      return;
    }

    if (msg.type === 'token') {
      state.activeAssistantText += msg.delta;
      if (state.activeAssistantBody) {
        state.activeAssistantBody.textContent = state.activeAssistantText;
        els.chatLog.scrollTop = els.chatLog.scrollHeight;
      }
      els.ttft.textContent = `${Math.round(msg.ttftMs)} ms`;
      els.tps.textContent = `${msg.tps.toFixed(1)}`;
      els.bw.textContent = `${msg.bandwidthGBs.toFixed(1)} GB/s`;
      const deltaRc = msg.liveObjects - state.baselineLiveObjects;
      els.rc.textContent = deltaRc === 0 ? 'Δ0 (0 leaked)' : `Δ${deltaRc}`;
      return;
    }

    if (msg.type === 'done') {
      if (msg.tail) state.activeAssistantText += msg.tail;
      if (state.activeAssistantBody) {
        state.activeAssistantBody.textContent = state.activeAssistantText || '(empty response)';
      }
      if (state.activeAssistantText) {
        state.history.push({ role: 'assistant', content: state.activeAssistantText });
      }
      state.activeAssistantBody = null;
      state.isGenerating = false;

      const ttftLabel = msg.reusedPrefixTokens > 0
        ? `${Math.round(msg.ttftMs)} ms (KV +${msg.reusedPrefixTokens})`
        : `${Math.round(msg.ttftMs)} ms`;
      els.ttft.textContent = ttftLabel;
      els.tps.textContent = `${msg.tps.toFixed(1)}`;
      els.bw.textContent = `${msg.bandwidthGBs.toFixed(1)} GB/s`;
      const deltaRc = msg.liveObjects - state.baselineLiveObjects;
      els.rc.textContent = deltaRc === 0 ? 'Δ0 (0 leaked)' : `Δ${deltaRc}`;
      if (els.proofRc) els.proofRc.textContent = deltaRc === 0 ? '0 leaked' : `Δ${deltaRc}`;

      const backendLabel = state.loadedBackend === 'webgpu' ? 'Taut WebGPU WGSL' : 'Taut Wasm32 SIMD';
      setStatus(msg.stopped ? `Stopped (${msg.tokens} tok)` : `Ready · ${backendLabel}`, 'ok');
      updateControls();
      return;
    }

    if (msg.type === 'error') {
      state.isLoading = false;
      state.isGenerating = false;
      state.pendingPrompt = null;
      state.activeAssistantBody = null;
      setProgress(false);
      setStatus('Error', 'err');
      appendMessage('sys', `Error: ${msg.message}`);
      updateControls();
    }
  });

  worker.addEventListener('error', (err) => {
    state.isLoading = false;
    state.isGenerating = false;
    setProgress(false);
    setStatus('Worker Error', 'err');
    appendMessage('sys', `Worker error: ${err.message || 'unknown failure'}`);
    updateControls();
  });

  worker.postMessage({ type: 'init' });
}

const INSPECTOR_TABS = {
  'tab-kernels-taut': { key: 'kernels_taut', url: './sources/taut_llm_kernels.taut', el: els.codeKernelsTaut, lang: 'taut' },
  'tab-kernels-wgsl': { key: 'kernels_wgsl', url: './taut_ai_kernels.wgsl', el: els.codeKernelsWgsl, lang: null },
  'tab-engine-taut': { key: 'engine_taut', url: './sources/taut_wasm_engine.taut', el: els.codeEngineTaut, lang: 'taut' },
};
const loadedInspectorTabs = new Set();

async function ensureInspectorTabLoaded(tabId) {
  const spec = INSPECTOR_TABS[tabId];
  if (!spec || !spec.el || loadedInspectorTabs.has(tabId)) return;
  loadedInspectorTabs.add(tabId);
  try {
    const resp = await fetch(spec.url);
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    const src = await resp.text();
    const hl = window.TautHighlight;
    if (spec.lang && hl) {
      spec.el.innerHTML = hl.highlight(src, spec.lang);
    } else {
      spec.el.textContent = src;
    }
  } catch {
    loadedInspectorTabs.delete(tabId);
  }
}

function setupInspectorTabs() {
  const tablist = document.getElementById('ai-inspector-tablist');
  if (!tablist) return;
  const tabs = Array.from(tablist.querySelectorAll('[role="tab"]'));
  const panels = tabs.map((t) => document.querySelector(`[role="tabpanel"][aria-labelledby="${t.id}"]`));

  function selectTab(targetTab, shouldFocus = false) {
    tabs.forEach((tab, i) => {
      const active = tab === targetTab;
      tab.setAttribute('aria-selected', String(active));
      tab.tabIndex = active ? 0 : -1;
      const panel = panels[i];
      if (panel) {
        if (active) {
          panel.removeAttribute('hidden');
          panel.tabIndex = 0;
        } else {
          panel.setAttribute('hidden', 'until-found');
          panel.removeAttribute('tabindex');
        }
      }
    });
    ensureInspectorTabLoaded(targetTab.id);
    targetTab.scrollIntoView({ block: 'nearest', inline: 'nearest' });
    if (shouldFocus) targetTab.focus();
  }

  tabs.forEach((tab, idx) => {
    tab.addEventListener('click', () => selectTab(tab, false));
    tab.addEventListener('keydown', (e) => {
      let next = null;
      if (e.key === 'ArrowRight') next = (idx + 1) % tabs.length;
      else if (e.key === 'ArrowLeft') next = (idx - 1 + tabs.length) % tabs.length;
      else if (e.key === 'Home') next = 0;
      else if (e.key === 'End') next = tabs.length - 1;
      if (next !== null) {
        e.preventDefault();
        selectTab(tabs[next], true);
      }
    });
  });

  // Reveal matching hidden tab panel during browser Find-in-Page (`hidden="until-found"`)
  panels.forEach((panel, idx) => {
    if (!panel) return;
    panel.addEventListener('beforematch', () => selectTab(tabs[idx], false));
  });
}

async function loadTautMeta() {
  try {
    const resp = await fetch('./taut_meta.json');
    if (!resp.ok) return;
    const meta = await resp.json();

    const wasmKb = (meta.wasm_bytes / 1024).toFixed(1);
    const wgslKb = (meta.wgsl_bytes / 1024).toFixed(1);

    if (els.proofWasm) els.proofWasm.textContent = `${wasmKb} KB .wasm`;
    if (els.proofWgsl) els.proofWgsl.textContent = `${wgslKb} KB · ${meta.kernel_count} kernels`;
    if (els.proofProofs) els.proofProofs.textContent = `${meta.total_proofs} proofs`;
    if (els.inspectorVersion) els.inspectorVersion.textContent = `Compiled by ${meta.compiler_version}`;

    if (els.metaKernelsTaut) {
      els.metaKernelsTaut.textContent = `examples/browser_ai/taut_llm_kernels.taut · ${meta.kernel_loc} lines · ${meta.kernel_count} @gpu.kernel functions · ${meta.kernel_proofs} static proofs`;
    }
    if (els.metaKernelsWgsl) {
      els.metaKernelsWgsl.textContent = `site/ai-demo/taut_ai_kernels.wgsl · ${meta.wgsl_loc} lines · ${wgslKb} KB · zero extensions · naga validated`;
    }
    if (els.metaEngineTaut) {
      els.metaEngineTaut.textContent = `examples/browser_ai/taut_wasm_engine.taut · ${meta.engine_loc} lines -> ${wasmKb} KB Wasm32 SIMD · ${meta.engine_proofs} static proofs`;
    }

    // Load only the visible default inspector tab; other tabs lazy-fetch on click (zero 3x WGSL duplication!)
    ensureInspectorTabLoaded('tab-kernels-taut');
  } catch {
    // Non-fatal if metadata is unavailable
  }
}

// Wire UI events
els.modelSelect.addEventListener('change', () => {
  state.preferLocal = false;
  els.localName.textContent = 'Any Q4_0 / Q4_1 / Q8_0 GGUF';
  renderCacheUi();
});
els.deviceSelect.addEventListener('change', updateControls);

els.maxTokens.addEventListener('input', () => {
  els.maxTokensVal.textContent = els.maxTokens.value;
});
els.tempSlider.addEventListener('input', () => {
  els.tempVal.textContent = formatTempLabel(els.tempSlider.value);
});
els.tempVal.textContent = formatTempLabel(els.tempSlider.value);

els.loadBtn.addEventListener('click', () => startLoad());

els.clearCacheBtn.addEventListener('click', () => {
  state.worker.postMessage({ type: 'clearCache', modelId: els.modelSelect.value });
});

els.clearBtn.addEventListener('click', () => {
  state.history = [];
  els.chatLog.innerHTML = '';
  appendMessage('sys', 'Conversation cleared. Model remains loaded in memory for instant next turn.');
});

els.stopBtn.addEventListener('click', () => {
  if (state.isGenerating) {
    state.worker.postMessage({ type: 'stop' });
  }
});

els.localFile.addEventListener('change', async (e) => {
  const file = e.target.files?.[0];
  if (!file) return;
  state.preferLocal = true;
  els.localName.textContent = `${file.name} (${(file.size / 1048576).toFixed(1)} MiB)`;
  try {
    const ab = await file.arrayBuffer();
    startLoad({ localBytes: ab, localName: file.name });
  } catch (err) {
    appendMessage('sys', `Failed to read local file: ${err.message}`);
  } finally {
    e.target.value = '';
  }
});

els.chatForm.addEventListener('submit', (e) => {
  e.preventDefault();
  sendPrompt(els.promptInput.value);
});

els.promptInput.addEventListener('keydown', (e) => {
  if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
    e.preventDefault();
    sendPrompt(els.promptInput.value);
  }
});

document.querySelectorAll('.ai-prompts .chip').forEach((chip) => {
  chip.addEventListener('click', () => {
    const prompt = chip.dataset.prompt || '';
    if (prompt) sendPrompt(prompt);
  });
});

setupInspectorTabs();
loadTautMeta();
initWorker();
