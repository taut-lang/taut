'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');
const { execFile } = require('child_process');

let client = null;
let proofGoalsPanel = null;
const reusableTerminals = new Map();

// --- Formally verified Taut Wasm32 Core (`packages/taut-vscode/vscode_core.taut`) ---
const _utf8Enc = new TextEncoder();
const _utf8Dec = new TextDecoder();
let _wasmCoreCache = undefined;

function loadTautWasmCore() {
  if (_wasmCoreCache !== undefined) {
    return _wasmCoreCache;
  }
  try {
    const wasmPath = path.join(__dirname, 'taut_vscode_core.wasm');
    if (!fs.existsSync(wasmPath)) {
      _wasmCoreCache = null;
      return null;
    }
    const bytes = fs.readFileSync(wasmPath);
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod, {});
    const ex = inst.exports;
    if (
      !ex.memory ||
      typeof ex.shell_quote !== 'function' ||
      typeof ex.classify_test_line !== 'function' ||
      typeof ex.taut_wasm_text_ptr !== 'function' ||
      typeof ex.taut_wasm_text_len !== 'function' ||
      typeof ex.taut_wasm_rc_dec !== 'function'
    ) {
      _wasmCoreCache = null;
      return null;
    }
    const writeText = (s) => {
      const raw = _utf8Enc.encode(String(s == null ? '' : s));
      if (typeof ex.taut_wasm_alloc_text_obj === 'function') {
        const h = ex.taut_wasm_alloc_text_obj(raw.length);
        const ptr = ex.taut_wasm_text_ptr(h);
        new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
        return h;
      }
      const ptr = ex.taut_wasm_alloc_bytes(raw.length);
      new Uint8Array(ex.memory.buffer, ptr, raw.length).set(raw);
      return ex.taut_wasm_text_from_mem(ptr, raw.length);
    };
    const readText = (h) => {
      const ptr = ex.taut_wasm_text_ptr(h);
      const len = ex.taut_wasm_text_len(h);
      return _utf8Dec.decode(new Uint8Array(ex.memory.buffer, ptr, len));
    };
    const withTexts = (strs, fn) => {
      const handles = strs.map(writeText);
      try {
        return fn(...handles);
      } finally {
        for (const h of handles) {
          ex.taut_wasm_rc_dec(h);
        }
      }
    };
    const callTextFn = (fnName, strs, extraArgs = []) =>
      withTexts(strs, (...hs) => {
        const outH = ex[fnName](...hs, ...extraArgs);
        try {
          return readText(outH);
        } finally {
          ex.taut_wasm_rc_dec(outH);
        }
      });
    const callIntFn = (fnName, strs, extraArgs = []) =>
      withTexts(strs, (...hs) => Number(ex[fnName](...hs, ...extraArgs)));

    _wasmCoreCache = {
      ex,
      shellQuote: (arg, isWin) => callTextFn('shell_quote', [arg], [BigInt(isWin ? 1 : 0)]),
      buildRunCommand: (bin, fp, backend, isWin) =>
        callTextFn('build_run_command', [bin, fp, backend || ''], [BigInt(isWin ? 1 : 0)]),
      buildTestCommand: (bin, fp, testName, backend, exact, isWin) =>
        callTextFn(
          'build_test_command',
          [bin, fp, testName || '', backend || ''],
          [BigInt(exact ? 1 : 0), BigInt(isWin ? 1 : 0)]
        ),
      classifyTestLine: (line) => callIntFn('classify_test_line', [line]),
      extractTestName: (line) => callTextFn('extract_test_name', [line]),
      extractTestDurationUs: (line) => callIntFn('extract_test_duration_us', [line]),
      extractFailureReason: (line) => callTextFn('extract_failure_reason', [line]),
      discoverTestsTsv: (source) => callTextFn('discover_tests_tsv', [source]),
      isTestFilename: (fp) => callIntFn('is_test_filename', [fp]) === 1,
      liveObjects: () =>
        typeof ex.taut_wasm_live_objects === 'function' ? Number(ex.taut_wasm_live_objects()) : 0,
    };
  } catch {
    _wasmCoreCache = null;
  }
  return _wasmCoreCache;
}

function getWasmCoreStatus() {
  const core = loadTautWasmCore();
  if (!core) {
    return { loaded: false, liveObjects: 0 };
  }
  return { loaded: true, liveObjects: core.liveObjects() };
}

function shellQuote(arg) {
  const s = String(arg == null ? '' : arg);
  const isWin = process.platform === 'win32';
  const wasm = loadTautWasmCore();
  if (wasm) {
    return wasm.shellQuote(s, isWin);
  }
  if (isWin) {
    if (/^[A-Za-z0-9_./:\\=-]+$/.test(s)) return s;
    return `"${s.replace(/"/g, '\\"')}"`;
  }
  if (/^[A-Za-z0-9_./:@=-]+$/.test(s)) return s;
  return `'${s.replace(/'/g, "'\\''")}'`;
}

function buildRunArgs(filePath, backend) {
  const args = ['run', filePath];
  if (backend && backend !== 'auto') {
    args.push('--backend', backend);
  }
  return args;
}

function buildRunCommand(tautBin, filePath, backend) {
  const wasm = loadTautWasmCore();
  if (wasm) {
    return wasm.buildRunCommand(
      String(tautBin || ''),
      String(filePath || ''),
      String(backend || 'auto'),
      process.platform === 'win32'
    );
  }
  return [tautBin, ...buildRunArgs(filePath, backend)].map(shellQuote).join(' ');
}

function buildTestArgs(filePath, testName, backend, exact = true) {
  const args = ['test', filePath];
  if (testName) {
    args.push('--filter', testName);
    if (exact) {
      args.push('--exact');
    }
  }
  if (backend && backend !== 'auto') {
    args.push('--backend', backend);
  }
  return args;
}

function buildTestCommand(tautBin, filePath, testName, backend, exact = true) {
  const wasm = loadTautWasmCore();
  if (wasm) {
    return wasm.buildTestCommand(
      String(tautBin || ''),
      String(filePath || ''),
      String(testName || ''),
      String(backend || 'auto'),
      Boolean(exact),
      process.platform === 'win32'
    );
  }
  return [tautBin, ...buildTestArgs(filePath, testName, backend, exact)].map(shellQuote).join(' ');
}

function parseTestOutput(stdout, stderr) {
  const results = new Map();
  const combined = `${stdout || ''}\n${stderr || ''}`;
  const lines = combined.split(/\r?\n/);
  const wasm = loadTautWasmCore();
  let lastFailedName = null;
  let globalErrorLines = [];
  let summary = null;

  for (const rawLine of lines) {
    if (wasm) {
      const kind = wasm.classifyTestLine(rawLine);
      if (kind === 1) {
        const name = wasm.extractTestName(rawLine);
        if (name) {
          lastFailedName = null;
          const durUs = wasm.extractTestDurationUs(rawLine);
          results.set(name, {
            passed: true,
            durationMs: durUs / 1000,
            message: '',
          });
        }
        continue;
      }
      if (kind === 2) {
        const name = wasm.extractTestName(rawLine);
        if (name) {
          lastFailedName = name;
          results.set(name, {
            passed: false,
            durationMs: 0,
            message: wasm.extractFailureReason(rawLine),
          });
        }
        continue;
      }
      if (kind === 3) {
        lastFailedName = null;
        summary = rawLine.trim();
        continue;
      }
      if (kind === 4 && lastFailedName) {
        const entry = results.get(lastFailedName);
        if (entry) {
          entry.message = entry.message ? `${entry.message}\n${rawLine.trim()}` : rawLine.trim();
        }
        continue;
      }
      if (kind === 5) {
        globalErrorLines.push(rawLine.trim());
      }
      continue;
    }

    const okMatch = /^\s*test\s+(\S+)\s+\.\.\.\s+ok(?:\s*\(([0-9.]+)ms.*\))?/.exec(rawLine);
    if (okMatch) {
      lastFailedName = null;
      results.set(okMatch[1], {
        passed: true,
        durationMs: okMatch[2] ? parseFloat(okMatch[2]) : 0,
        message: '',
      });
      continue;
    }
    const failMatch = /^\s*test\s+(\S+)\s+\.\.\.\s+FAILED(?:\s*\((.*)\))?/.exec(rawLine);
    if (failMatch) {
      lastFailedName = failMatch[1];
      results.set(lastFailedName, {
        passed: false,
        durationMs: 0,
        message: (failMatch[2] || 'Test failed').trim(),
      });
      continue;
    }
    if (/^\s*test result:/.test(rawLine)) {
      lastFailedName = null;
      summary = rawLine.trim();
      continue;
    }
    if (lastFailedName && /^\s{4,}\S/.test(rawLine)) {
      const entry = results.get(lastFailedName);
      if (entry) {
        entry.message = entry.message ? `${entry.message}\n${rawLine.trim()}` : rawLine.trim();
      }
      continue;
    }
    if (
      /^FAIL-CLOSED:/.test(rawLine) ||
      /^FAIL\s+`/.test(rawLine) ||
      /^\s*error\[/.test(rawLine) ||
      /^error:/.test(rawLine)
    ) {
      globalErrorLines.push(rawLine.trim());
    }
  }

  return {
    results,
    summary,
    globalError: globalErrorLines.length > 0 ? globalErrorLines.join('\n') : null,
  };
}

function discoverTestsFallback(text) {
  const src = String(text || '');
  const lines = src.split(/\r?\n/);
  const wasm = loadTautWasmCore();
  if (wasm) {
    const tsv = wasm.discoverTestsTsv(src);
    if (!tsv) return [];
    const tests = [];
    for (const row of tsv.split('\n')) {
      if (!row) continue;
      const parts = row.split('\t');
      if (parts.length < 2) continue;
      const name = parts[0];
      const lineIdx = Number(parts[1]);
      const line = lines[lineIdx] || '';
      const col = Math.max(0, line.indexOf(name));
      tests.push({
        name,
        range: { start: { line: lineIdx, character: 0 }, end: { line: lineIdx, character: line.length } },
        selectionRange: { start: { line: lineIdx, character: col }, end: { line: lineIdx, character: col + name.length } },
      });
    }
    return tests;
  }
  const tests = [];
  let pendingTestAttr = false;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const trimmed = line.trim();
    if (!trimmed || trimmed.startsWith('//')) {
      continue;
    }
    if (/^@test\b/.test(trimmed)) {
      const inlineFn = /\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(line);
      if (inlineFn) {
        const name = inlineFn[1];
        const col = line.indexOf(name, inlineFn.index);
        tests.push({
          name,
          range: { start: { line: i, character: 0 }, end: { line: i, character: line.length } },
          selectionRange: { start: { line: i, character: col }, end: { line: i, character: col + name.length } },
        });
        pendingTestAttr = false;
      } else {
        pendingTestAttr = true;
      }
      continue;
    }
    if (trimmed.startsWith('@')) {
      continue;
    }
    const testFnMatch = /^(?:pub(?:\(pkg\))?\s+)?(?:pure\s+|async\s+|unsafe\s+)*test\s+(?:pure\s+|async\s+|unsafe\s+)*fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(trimmed);
    if (testFnMatch) {
      const name = testFnMatch[1];
      const col = line.indexOf(name);
      tests.push({
        name,
        range: { start: { line: i, character: 0 }, end: { line: i, character: line.length } },
        selectionRange: { start: { line: i, character: col }, end: { line: i, character: col + name.length } },
      });
      pendingTestAttr = false;
      continue;
    }
    if (pendingTestAttr) {
      const fnMatch = /^(?:pub(?:\(pkg\))?\s+)?(?:pure\s+|async\s+|unsafe\s+)*fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(trimmed);
      if (fnMatch) {
        const name = fnMatch[1];
        const col = line.indexOf(name);
        tests.push({
          name,
          range: { start: { line: i, character: 0 }, end: { line: i, character: line.length } },
          selectionRange: { start: { line: i, character: col }, end: { line: i, character: col + name.length } },
        });
      }
      pendingTestAttr = false;
    }
  }
  return tests;
}

function readLspConfig(vscode) {
  const cfg = vscode.workspace.getConfiguration('taut');
  return {
    taut: {
      inlayHints: {
        types: cfg.get('inlayHints.types', true),
        parameters: cfg.get('inlayHints.parameters', true),
        proofBadges: cfg.get('inlayHints.proofBadges', true),
      },
      codeLens: {
        enabled: cfg.get('codeLens.enabled', true),
        proofSummary: cfg.get('codeLens.proofSummary', true),
      },
    },
  };
}

function formatCounterexampleHint(diag) {
  if (!diag) return null;
  if (diag.data && typeof diag.data === 'object' && diag.data.counterexample) {
    const entries = Object.entries(diag.data.counterexample);
    if (entries.length > 0) {
      return `⚡ counterexample: ${entries.map(([k, v]) => `${k} = ${v}`).join(', ')}`;
    }
  }
  const msg = String(diag.message || '');
  const m = /counterexample:\s*([^\n]+)/i.exec(msg);
  if (m && m[1] && m[1].trim()) {
    return `⚡ counterexample: ${m[1].trim()}`;
  }
  return null;
}

function escapeHtml(raw) {
  return String(raw == null ? '' : raw)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function renderProofGoalsHtml(resp) {
  if (!resp || !resp.inProof) {
    return `<!DOCTYPE html><html><body style="font-family:var(--vscode-font-family);color:var(--vscode-foreground);padding:12px;">
      <h3 style="margin:0 0 8px 0;">Taut Layer-3 Proof Goals</h3>
      <p style="opacity:0.75;">Place your cursor inside a <code>proof { ... }</code> tactic block to inspect live hypotheses, open goals (<code>⊢</code>), and kernel status.</p>
    </body></html>`;
  }
  const status = resp.status || 'open';
  const badgeColor = status === 'proved'
    ? 'var(--vscode-testing-iconPassed, #2ea043)'
    : status === 'error'
      ? 'var(--vscode-errorForeground, #f85149)'
      : 'var(--vscode-editorInfo-foreground, #3794ff)';
  const badgeLabel = status === 'proved'
    ? 'Q.E.D. (Kernel Verified)'
    : status === 'error'
      ? 'Tactic Error'
      : `Open Goals (${(resp.goals || []).length})`;
  const stepInfo = typeof resp.stepIndex === 'number'
    ? ` · after tactic #${resp.stepIndex + 1}`
    : ' · initial goal';
  const errorBlock = resp.error
    ? `<div style="margin:10px 0;padding:8px 10px;border-left:3px solid var(--vscode-errorForeground,#f85149);background:rgba(248,81,73,0.1);font-family:var(--vscode-editor-font-family);font-size:12px;">${escapeHtml(resp.error)}</div>`
    : '';
  const goals = Array.isArray(resp.goals) ? resp.goals : [];
  let goalsHtml = '';
  if (goals.length === 0 && status === 'proved') {
    goalsHtml = `<div style="margin-top:12px;padding:10px 12px;border-radius:6px;border:1px solid ${badgeColor};font-weight:600;color:${badgeColor};">✓ No goals remaining — Q.E.D.</div>`;
  } else {
    goalsHtml = goals.map((g, i) => {
      const hyps = Array.isArray(g.hyps) ? g.hyps : [];
      const hypsHtml = hyps.length === 0
        ? '<div style="opacity:0.6;font-style:italic;">(no local hypotheses)</div>'
        : hyps.map((h) => `<div><span style="color:var(--vscode-symbolIcon-variableForeground,#9cdcfe);">${escapeHtml(h.name)}</span> : <span>${escapeHtml(h.ty)}</span></div>`).join('');
      return `<div style="margin-top:10px;padding:10px 12px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:13px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:6px;">Goal #${i + 1}</div>
        ${hypsHtml}
        <div style="margin-top:6px;padding-top:6px;border-top:1px dashed var(--vscode-panel-border,#444);font-weight:600;">⊢ ${escapeHtml(g.target)}</div>
      </div>`;
    }).join('');
  }
  return `<!DOCTYPE html><html><body style="font-family:var(--vscode-font-family);color:var(--vscode-foreground);padding:12px;line-height:1.45;">
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;">
      <h3 style="margin:0;"><code>${escapeHtml(resp.theorem || 'proof')}</code><span style="font-weight:400;font-size:12px;opacity:0.75;">${escapeHtml(stepInfo)}</span></h3>
      <span style="padding:2px 8px;border-radius:999px;font-size:11px;font-weight:600;border:1px solid ${badgeColor};color:${badgeColor};">${escapeHtml(badgeLabel)}</span>
    </div>
    ${resp.goalType ? `<div style="margin-top:6px;font-family:var(--vscode-editor-font-family);font-size:12px;opacity:0.85;">Statement: <code>${escapeHtml(resp.goalType)}</code></div>` : ''}
    ${errorBlock}
    ${goalsHtml}
  </body></html>`;
}

function resolveTautExecutable(vscode) {
  const cfg = vscode.workspace.getConfiguration('taut');
  const configured = (cfg.get('executable') || 'taut').trim();
  if (configured !== 'taut' && configured !== '') {
    return configured;
  }

  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const root = folder.uri.fsPath;
    for (const rel of ['target/release/taut', 'target/debug/taut']) {
      const candidate = path.join(root, rel);
      if (fs.existsSync(candidate)) {
        return candidate;
      }
    }
  }

  const home = os.homedir();
  for (const candidate of [
    path.join(home, '.local', 'bin', 'taut'),
    path.join(home, '.cargo', 'bin', 'taut'),
    '/opt/homebrew/bin/taut',
    '/usr/local/bin/taut',
  ]) {
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }

  return 'taut';
}

function resolveFilePathArg(vscode, filePathArg) {
  if (typeof filePathArg === 'string' && filePathArg.trim()) {
    return filePathArg;
  }
  if (filePathArg && typeof filePathArg === 'object' && typeof filePathArg.fsPath === 'string') {
    return filePathArg.fsPath;
  }
  const editor = vscode.window.activeTextEditor;
  if (editor && editor.document && editor.document.languageId === 'taut') {
    return editor.document.uri.fsPath;
  }
  return null;
}

async function saveDirtyTautDocs(vscode, targetPath) {
  const docs = vscode.workspace.textDocuments || [];
  const targetDir = targetPath ? path.dirname(path.resolve(targetPath)) : null;
  for (const doc of docs) {
    if (!doc.isDirty || doc.isUntitled) continue;
    if (doc.languageId === 'taut' || (targetPath && path.resolve(doc.uri.fsPath) === path.resolve(targetPath))) {
      if (!targetDir || path.dirname(path.resolve(doc.uri.fsPath)).startsWith(targetDir) || doc.languageId === 'taut') {
        await doc.save();
      }
    }
  }
}

function getOrCreateTerminal(vscode, name, cwd) {
  const existing = reusableTerminals.get(name);
  if (existing && existing.exitStatus === undefined) {
    return existing;
  }
  const term = vscode.window.createTerminal({ name, cwd });
  reusableTerminals.set(name, term);
  return term;
}

async function startClient(vscode, outputChannel) {
  const { LanguageClient } = require('vscode-languageclient/node');
  const command = resolveTautExecutable(vscode);
  outputChannel.appendLine(`[taut] Starting language server: ${command} lsp`);

  const serverOptions = {
    run: { command, args: ['lsp'] },
    debug: { command, args: ['lsp'] },
  };

  const watcher = vscode.workspace.createFileSystemWatcher('**/*.{taut,toml}');
  const clientOptions = {
    documentSelector: [{ scheme: 'file', language: 'taut' }],
    outputChannel,
    initializationOptions: readLspConfig(vscode),
    synchronize: {
      configurationSection: 'taut',
      fileEvents: watcher,
    },
  };

  client = new LanguageClient(
    'tautLanguageServer',
    'Taut Language Server',
    serverOptions,
    clientOptions
  );

  await client.start();
  return watcher;
}

function setupTestController(vscode, context, outputChannel) {
  if (!vscode.tests || typeof vscode.tests.createTestController !== 'function') {
    return null;
  }
  const controller = vscode.tests.createTestController('tautTests', 'Taut Tests');
  context.subscriptions.push(controller);

  const toVsRange = (r) => {
    if (!r || !r.start || !r.end) return undefined;
    return new vscode.Range(
      new vscode.Position(r.start.line, r.start.character),
      new vscode.Position(r.end.line, r.end.character)
    );
  };

  async function discoverFileTests(uri, textOpt) {
    let tests = null;
    if (client) {
      try {
        const resp = await client.sendRequest('taut/listTests', {
          textDocument: { uri: uri.toString() },
        });
        if (resp && Array.isArray(resp.tests)) {
          tests = resp.tests;
        }
      } catch (_err) {
        // Fallback below while server is starting or restarting
      }
    }
    if (!tests) {
      let src = textOpt;
      if (src == null) {
        try {
          src = fs.readFileSync(uri.fsPath, 'utf8');
        } catch (_err) {
          return [];
        }
      }
      tests = discoverTestsFallback(src);
    }
    return tests;
  }

  async function refreshFileTests(uri, textOpt) {
    if (!uri || uri.scheme !== 'file' || !uri.fsPath.endsWith('.taut')) {
      return;
    }
    const tests = await discoverFileTests(uri, textOpt);
    const fileId = uri.toString();
    if (!tests || tests.length === 0) {
      controller.items.delete(fileId);
      return;
    }
    const label = vscode.workspace.asRelativePath(uri, false);
    let fileItem = controller.items.get(fileId);
    if (!fileItem) {
      fileItem = controller.createTestItem(fileId, label, uri);
      controller.items.add(fileItem);
    } else {
      fileItem.label = label;
    }
    const keepIds = new Set();
    for (const t of tests) {
      const testId = `${fileId}::${t.name}`;
      keepIds.add(testId);
      let child = fileItem.children.get(testId);
      if (!child) {
        child = controller.createTestItem(testId, t.name, uri);
        fileItem.children.add(child);
      }
      const rng = toVsRange(t.selectionRange || t.range);
      if (rng) {
        child.range = rng;
      }
    }
    fileItem.children.forEach((child) => {
      if (!keepIds.has(child.id)) {
        fileItem.children.delete(child.id);
      }
    });
  }

  async function discoverWorkspaceTests() {
    for (const doc of vscode.workspace.textDocuments || []) {
      if (doc.languageId === 'taut' && doc.uri.scheme === 'file') {
        await refreshFileTests(doc.uri, doc.getText());
      }
    }
    try {
      const uris = await vscode.workspace.findFiles(
        '**/*_test.taut',
        '{**/target/**,**/node_modules/**,**/.git/**,**/.taut-cache/**}',
        256
      );
      for (const u of uris) {
        await refreshFileTests(u, null);
      }
    } catch (err) {
      outputChannel.appendLine(`[taut] Workspace test discovery error: ${err && err.message ? err.message : String(err)}`);
    }
  }

  controller.refreshHandler = async () => {
    await discoverWorkspaceTests();
  };

  controller.resolveHandler = async (item) => {
    if (!item) {
      await discoverWorkspaceTests();
    } else if (item.uri) {
      await refreshFileTests(item.uri, null);
    }
  };

  const runProfile = controller.createRunProfile(
    'Run Taut Tests',
    vscode.TestRunProfileKind.Run,
    async (request, token) => {
      const run = controller.createTestRun(request);
      const byFile = new Map();

      const enqueueItem = (item) => {
        if (!item) return;
        if (request.exclude && request.exclude.includes(item)) return;
        if (item.children && item.children.size > 0) {
          item.children.forEach((child) => enqueueItem(child));
        } else if (item.uri) {
          const filePath = item.uri.fsPath;
          if (!byFile.has(filePath)) {
            byFile.set(filePath, { fileItem: item.parent, items: [] });
          }
          byFile.get(filePath).items.push(item);
        }
      };

      if (request.include && request.include.length > 0) {
        for (const inc of request.include) {
          enqueueItem(inc);
        }
      } else {
        controller.items.forEach((fileItem) => enqueueItem(fileItem));
      }

      const tautBin = resolveTautExecutable(vscode);
      const cfg = vscode.workspace.getConfiguration('taut');
      const backend = cfg.get('test.backend', 'auto');

      for (const [filePath, group] of byFile.entries()) {
        if (token.isCancellationRequested) break;
        await saveDirtyTautDocs(vscode, filePath);
        for (const it of group.items) {
          run.started(it);
        }
        const totalInFile = group.fileItem ? group.fileItem.children.size : group.items.length;
        const singleName = group.items.length === 1 && totalInFile > 1 ? group.items[0].label : null;
        const args = buildTestArgs(filePath, singleName, backend, true);

        run.appendOutput(`$ ${[tautBin, ...args].map(shellQuote).join(' ')}\r\n`);

        await new Promise((resolve) => {
          const child = execFile(
            tautBin,
            args,
            {
              cwd: path.dirname(filePath),
              maxBuffer: 16 * 1024 * 1024,
            },
            (err, stdout, stderr) => {
              const outStr = String(stdout || '');
              const errStr = String(stderr || '');
              if (outStr) {
                run.appendOutput(outStr.replace(/\r?\n/g, '\r\n'));
              }
              if (errStr) {
                run.appendOutput(errStr.replace(/\r?\n/g, '\r\n'));
              }
              const parsed = parseTestOutput(outStr, errStr);
              for (const it of group.items) {
                const hit = parsed.results.get(it.label);
                if (hit) {
                  if (hit.passed) {
                    run.passed(it, hit.durationMs);
                  } else {
                    const msg = new vscode.TestMessage(hit.message || 'Test failed');
                    if (it.uri && it.range) {
                      msg.location = new vscode.Location(it.uri, it.range);
                    }
                    run.failed(it, msg, hit.durationMs);
                  }
                } else if (err || parsed.globalError) {
                  const reason = parsed.globalError || errStr.trim() || (err && err.message) || 'Test execution failed';
                  const msg = new vscode.TestMessage(reason);
                  if (it.uri && it.range) {
                    msg.location = new vscode.Location(it.uri, it.range);
                  }
                  run.failed(it, msg);
                } else {
                  run.skipped(it);
                }
              }
              resolve();
            }
          );
          const cancelDisp = token.onCancellationRequested(() => {
            try {
              child.kill();
            } catch (_e) {}
          });
          child.on('exit', () => cancelDisp.dispose());
        });
      }

      run.end();
    },
    true
  );
  context.subscriptions.push(runProfile);

  const testTimers = new Map();
  const scheduleRefreshDoc = (doc) => {
    if (!doc || doc.languageId !== 'taut' || doc.uri.scheme !== 'file') return;
    const key = doc.uri.toString();
    if (testTimers.has(key)) clearTimeout(testTimers.get(key));
    testTimers.set(
      key,
      setTimeout(() => {
        testTimers.delete(key);
        refreshFileTests(doc.uri, doc.getText());
      }, 250)
    );
  };

  const testWatcher = vscode.workspace.createFileSystemWatcher('**/*.taut');
  context.subscriptions.push(
    testWatcher,
    testWatcher.onDidCreate((u) => refreshFileTests(u, null)),
    testWatcher.onDidChange((u) => refreshFileTests(u, null)),
    testWatcher.onDidDelete((u) => controller.items.delete(u.toString())),
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === 'taut') refreshFileTests(doc.uri, doc.getText());
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => scheduleRefreshDoc(ev.document)),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId === 'taut') refreshFileTests(doc.uri, doc.getText());
    })
  );

  discoverWorkspaceTests();
  return controller;
}

async function activate(context) {
  const vscode = require('vscode');
  const outputChannel = vscode.window.createOutputChannel('Taut Language Server');
  context.subscriptions.push(outputChannel);

  context.subscriptions.push(
    vscode.window.onDidCloseTerminal((term) => {
      for (const [k, v] of reusableTerminals.entries()) {
        if (v === term) {
          reusableTerminals.delete(k);
        }
      }
    })
  );

  const watcher = await startClient(vscode, outputChannel);
  context.subscriptions.push(watcher);

  setupTestController(vscode, context, outputChannel);

  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration((ev) => {
      if (ev.affectsConfiguration('taut') && client) {
        client.sendNotification('workspace/didChangeConfiguration', {
          settings: readLspConfig(vscode),
        });
      }
    })
  );

  const restartCmd = vscode.commands.registerCommand('taut.restartServer', async () => {
    outputChannel.appendLine('[taut] Restarting Taut Language Server...');
    if (client) {
      await client.stop();
      client = null;
    }
    const newWatcher = await startClient(vscode, outputChannel);
    context.subscriptions.push(newWatcher);
    vscode.window.showInformationMessage('Taut Language Server restarted.');
  });
  context.subscriptions.push(restartCmd);

  const runFileCmd = vscode.commands.registerCommand('taut.runFile', async (filePathArg) => {
    const filePath = resolveFilePathArg(vscode, filePathArg);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut file to run with Taut.');
      return;
    }
    await saveDirtyTautDocs(vscode, filePath);
    const cmd = resolveTautExecutable(vscode);
    const backend = vscode.workspace.getConfiguration('taut').get('run.backend', 'auto');
    const term = getOrCreateTerminal(vscode, 'Taut Run', path.dirname(filePath));
    term.show(true);
    term.sendText(buildRunCommand(cmd, filePath, backend));
  });
  context.subscriptions.push(runFileCmd);

  const debugCmd = vscode.commands.registerCommand('taut.debugFile', async (filePathArg) => {
    const filePath = resolveFilePathArg(vscode, filePathArg);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut file to build & debug with Taut.');
      return;
    }
    await saveDirtyTautDocs(vscode, filePath);
    const cmd = resolveTautExecutable(vscode);
    const outBin = path.join(os.tmpdir(), `taut_dbg_${path.basename(filePath, '.taut')}`);
    outputChannel.appendLine(`[taut] Building DWARF debug binary: ${cmd} build ${filePath} -g --opt O0 -o ${outBin}`);
    execFile(cmd, ['build', filePath, '-g', '--opt', 'O0', '-o', outBin], async (err, stdout, stderr) => {
      if (err) {
        outputChannel.show(true);
        outputChannel.appendLine(stderr || stdout || String(err));
        vscode.window.showErrorMessage(`Taut debug build failed: ${stderr || err.message}`);
        return;
      }
      outputChannel.appendLine(stdout);
      const debugType = vscode.extensions.getExtension('vadimcn.vscode-lldb') ? 'lldb' : 'cppdbg';
      const lldbScript = path.resolve(__dirname, '..', 'lldb_taut.py');
      const gdbScript = path.resolve(__dirname, '..', 'gdb_taut.py');
      const useGdb = process.platform === 'linux' && debugType !== 'lldb';
      const launchCfg = {
        name: `Taut Debug (${path.basename(filePath)})`,
        type: debugType,
        request: 'launch',
        program: outBin,
        cwd: path.dirname(filePath),
        MIMode: useGdb ? 'gdb' : 'lldb',
      };
      if (debugType === 'lldb' && fs.existsSync(lldbScript)) {
        launchCfg.initCommands = [`command script import "${lldbScript}"`];
      } else if (useGdb && fs.existsSync(gdbScript)) {
        launchCfg.setupCommands = [{ text: `source ${gdbScript}`, ignoreFailures: true }];
      }
      await vscode.debug.startDebugging(vscode.workspace.workspaceFolders?.[0], launchCfg);
    });
  });
  context.subscriptions.push(debugCmd);

  const runTestCmd = vscode.commands.registerCommand('taut.runTest', async (filePathArg, testNameArg) => {
    const filePath = resolveFilePathArg(vscode, filePathArg);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut test file to run Taut tests.');
      return;
    }
    await saveDirtyTautDocs(vscode, filePath);
    const cmd = resolveTautExecutable(vscode);
    const backend = vscode.workspace.getConfiguration('taut').get('test.backend', 'auto');
    const testName = typeof testNameArg === 'string' && testNameArg.trim() ? testNameArg.trim() : null;
    const term = getOrCreateTerminal(vscode, 'Taut Test', path.dirname(filePath));
    term.show(true);
    term.sendText(buildTestCommand(cmd, filePath, testName, backend, true));
  });
  context.subscriptions.push(runTestCmd);

  const runAllTestsCmd = vscode.commands.registerCommand('taut.runAllTests', async (filePathArg) => {
    const filePath = resolveFilePathArg(vscode, filePathArg);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut test file to run all Taut tests.');
      return;
    }
    await saveDirtyTautDocs(vscode, filePath);
    const cmd = resolveTautExecutable(vscode);
    const backend = vscode.workspace.getConfiguration('taut').get('test.backend', 'auto');
    const term = getOrCreateTerminal(vscode, 'Taut Test', path.dirname(filePath));
    term.show(true);
    term.sendText(buildTestCommand(cmd, filePath, null, backend, false));
  });
  context.subscriptions.push(runAllTestsCmd);

  const emitReproCmd = vscode.commands.registerCommand('taut.emitRepro', async (filePathArg, fnNameArg) => {
    const filePath = resolveFilePathArg(vscode, filePathArg);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut file to emit a counterexample repro test.');
      return;
    }
    await saveDirtyTautDocs(vscode, filePath);
    const cmd = resolveTautExecutable(vscode);
    const stem = path.basename(filePath, '.taut');
    const suffix = typeof fnNameArg === 'string' && fnNameArg.trim() ? `_${fnNameArg.trim()}` : '';
    const outFile = path.join(path.dirname(filePath), `${stem}${suffix}_repro_test.taut`);
    outputChannel.appendLine(`[taut] Emitting counterexample repro: ${cmd} check ${filePath} --emit-repro-test ${outFile}`);
    execFile(cmd, ['check', filePath, '--emit-repro-test', outFile], async (_err, stdout, stderr) => {
      if (stdout) outputChannel.appendLine(stdout);
      if (stderr) outputChannel.appendLine(stderr);
      if (fs.existsSync(outFile)) {
        const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(outFile));
        await vscode.window.showTextDocument(doc, { preview: false, viewColumn: vscode.ViewColumn.Beside });
        vscode.window.showInformationMessage(`Generated counterexample repro test: ${path.basename(outFile)}`);
      } else {
        outputChannel.show(true);
        vscode.window.showWarningMessage('No counterexample repro test was generated (check Taut Language Server output).');
      }
    });
  });
  context.subscriptions.push(emitReproCmd);

  const expandMacroCmd = vscode.commands.registerCommand('taut.expandMacro', async (uriArg, lineArg, colArg) => {
    if (!client) {
      vscode.window.showWarningMessage('Taut Language Server is not running.');
      return;
    }
    const editor = vscode.window.activeTextEditor;
    const uri = uriArg || (editor && editor.document.uri.toString());
    const line = typeof lineArg === 'number' ? lineArg : (editor ? editor.selection.active.line : 0);
    const character = typeof colArg === 'number' ? colArg : (editor ? editor.selection.active.character : 0);
    if (!uri) {
      return;
    }
    const resp = await client.sendRequest('taut/expandMacro', {
      textDocument: { uri },
      position: { line, character },
    });
    const content = (resp && resp.expanded) ? resp.expanded : '// No macro expansion available.';
    const doc = await vscode.workspace.openTextDocument({ content, language: 'taut' });
    await vscode.window.showTextDocument(doc, { preview: true, viewColumn: vscode.ViewColumn.Beside });
  });
  context.subscriptions.push(expandMacroCmd);

  let proofGoalsTimer = null;
  async function refreshProofGoals(editor) {
    if (!proofGoalsPanel || !client || !editor || editor.document.languageId !== 'taut') {
      return;
    }
    try {
      const pos = editor.selection.active;
      const resp = await client.sendRequest('taut/proofGoals', {
        textDocument: { uri: editor.document.uri.toString() },
        position: { line: pos.line, character: pos.character },
      });
      if (proofGoalsPanel) {
        proofGoalsPanel.webview.html = renderProofGoalsHtml(resp);
      }
    } catch (err) {
      outputChannel.appendLine(`[taut] taut/proofGoals request failed: ${err && err.message ? err.message : String(err)}`);
    }
  }

  function scheduleRefreshProofGoals(editor) {
    if (!proofGoalsPanel) return;
    if (proofGoalsTimer) clearTimeout(proofGoalsTimer);
    proofGoalsTimer = setTimeout(() => {
      proofGoalsTimer = null;
      refreshProofGoals(editor || vscode.window.activeTextEditor);
    }, 60);
  }

  const showProofGoalsCmd = vscode.commands.registerCommand('taut.showProofGoals', async () => {
    if (!proofGoalsPanel) {
      proofGoalsPanel = vscode.window.createWebviewPanel(
        'tautProofGoals',
        'Taut Proof Goals',
        { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
        { enableScripts: false, retainContextWhenHidden: true }
      );
      proofGoalsPanel.onDidDispose(() => {
        proofGoalsPanel = null;
      }, null, context.subscriptions);
    } else {
      proofGoalsPanel.reveal(vscode.ViewColumn.Beside, true);
    }
    proofGoalsPanel.webview.html = renderProofGoalsHtml(null);
    await refreshProofGoals(vscode.window.activeTextEditor);
  });
  context.subscriptions.push(showProofGoalsCmd);

  const counterexampleDecoType = vscode.window.createTextEditorDecorationType({
    after: {
      margin: '0 0 0 1.5em',
      color: new vscode.ThemeColor('editorWarning.foreground'),
      fontStyle: 'italic',
    },
    isWholeLine: true,
  });
  context.subscriptions.push(counterexampleDecoType);

  function refreshCounterexampleDecorations(editor) {
    if (!editor || editor.document.languageId !== 'taut') {
      return;
    }
    const diags = vscode.languages.getDiagnostics(editor.document.uri) || [];
    const perLine = new Map();
    for (const d of diags) {
      const hint = formatCounterexampleHint(d);
      if (!hint) continue;
      const line = d.range && d.range.start ? d.range.start.line : 0;
      if (!perLine.has(line)) {
        perLine.set(line, hint);
      }
    }
    const decos = [];
    for (const [line, hint] of perLine.entries()) {
      if (line >= 0 && line < editor.document.lineCount) {
        const range = editor.document.lineAt(line).range;
        decos.push({
          range,
          renderOptions: { after: { contentText: hint } },
        });
      }
    }
    editor.setDecorations(counterexampleDecoType, decos);
  }

  context.subscriptions.push(
    vscode.languages.onDidChangeDiagnostics(() => {
      refreshCounterexampleDecorations(vscode.window.activeTextEditor);
    }),
    vscode.window.onDidChangeTextEditorSelection((ev) => {
      if (ev.textEditor && ev.textEditor.document.languageId === 'taut') {
        scheduleRefreshProofGoals(ev.textEditor);
      }
    }),
    vscode.window.onDidChangeActiveTextEditor((ed) => {
      if (ed && ed.document.languageId === 'taut') {
        scheduleRefreshProofGoals(ed);
        refreshCounterexampleDecorations(ed);
      }
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      const ed = vscode.window.activeTextEditor;
      if (ed && ev.document === ed.document && ed.document.languageId === 'taut') {
        scheduleRefreshProofGoals(ed);
      }
    })
  );
  refreshCounterexampleDecorations(vscode.window.activeTextEditor);
}

async function deactivate() {
  if (!client) {
    return undefined;
  }
  const c = client;
  client = null;
  return c.stop();
}

module.exports = {
  activate,
  deactivate,
  getWasmCoreStatus,
  shellQuote,
  buildRunArgs,
  buildRunCommand,
  buildTestArgs,
  buildTestCommand,
  parseTestOutput,
  discoverTestsFallback,
  readLspConfig,
  resolveTautExecutable,
  renderProofGoalsHtml,
  formatCounterexampleHint,
};
