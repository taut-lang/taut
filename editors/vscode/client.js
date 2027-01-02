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
      proofDisplay: {
        style: normalizeProofDisplayStyle(cfg.get('proofDisplay.style', 'default')),
      },
    },
  };
}

const PROOF_DISPLAY_STYLES = ['default', 'math', 'programming'];

function normalizeProofDisplayStyle(style) {
  const s = String(style || 'default').trim().toLowerCase();
  return PROOF_DISPLAY_STYLES.includes(s) ? s : 'default';
}

function getProofDisplayStatusLabel(style) {
  const norm = normalizeProofDisplayStyle(style);
  if (norm === 'math') return '$(symbol-operator) Taut: Math (∀⊢⇒)';
  if (norm === 'programming') return '$(symbol-operator) Taut: Code (forall/=>)';
  return '$(symbol-operator) Taut: Default';
}

function isIdentChar(ch) {
  if (!ch) return false;
  const c = ch.charCodeAt(0);
  return (
    (c >= 97 && c <= 122) ||
    (c >= 65 && c <= 90) ||
    (c >= 48 && c <= 57) ||
    c === 95
  );
}

function isIdentStart(ch) {
  if (!ch) return false;
  const c = ch.charCodeAt(0);
  return (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || c === 95;
}

const MATH_KEYWORD_MAP = {
  requires: { glyph: '⊩', kind: 'clause' },
  ensures: { glyph: '⊢', kind: 'clause' },
  invariant: { glyph: '□', kind: 'clause' },
  decreases: { glyph: '↓', kind: 'clause' },
  forall: { glyph: '∀', kind: 'quantifier' },
  exists: { glyph: '∃', kind: 'quantifier' },
};

const MATH_OP_RULES = [
  ['==>', '⇒'],
  ['=>', '⇒'],
  ['->', '→'],
  ['&&', '∧'],
  ['||', '∨'],
  ['!=', '≠'],
  ['<=', '≤'],
  ['>=', '≥'],
  ['==', '='],
];

const PROG_SYMBOL_RULES = [
  { sym: '⊢ₚ', rep: 'requires', kind: 'clause', wordSpace: true },
  { sym: '⊩', rep: 'requires', kind: 'clause', wordSpace: true },
  { sym: '⊢', rep: 'ensures', kind: 'clause', wordSpace: true },
  { sym: '⊨', rep: 'ensures', kind: 'clause', wordSpace: true },
  { sym: '□', rep: 'invariant', kind: 'clause', wordSpace: true },
  { sym: '↓', rep: 'decreases', kind: 'clause', wordSpace: true },
  { sym: '∀', rep: 'forall', kind: 'quantifier', wordSpace: true },
  { sym: '∃', rep: 'exists', kind: 'quantifier', wordSpace: true },
  { sym: '⇒', rep: '=>', kind: 'operator', wordSpace: false },
  { sym: '→', rep: '->', kind: 'operator', wordSpace: false },
  { sym: '∧', rep: '&&', kind: 'operator', wordSpace: false },
  { sym: '∨', rep: '||', kind: 'operator', wordSpace: false },
  { sym: '≠', rep: '!=', kind: 'operator', wordSpace: false },
  { sym: '≤', rep: '<=', kind: 'operator', wordSpace: false },
  { sym: '≥', rep: '>=', kind: 'operator', wordSpace: false },
  { sym: '¬', rep: '!', kind: 'operator', wordSpace: false },
];

/**
 * Pure, deterministic proof-text transformer used by the Proof Goals Infoview,
 * hover summaries, and tests. Strictly preserves string literals and comments.
 */
function formatProofText(text, style) {
  const raw = String(text == null ? '' : text);
  const mode = normalizeProofDisplayStyle(style);
  if (mode === 'default' || raw.length === 0) {
    return raw;
  }

  let out = '';
  let i = 0;
  const n = raw.length;
  let inBlockComment = false;
  let inTripleString = false;

  while (i < n) {
    if (inBlockComment) {
      if (raw[i] === '*' && raw[i + 1] === '/') {
        out += '*/';
        i += 2;
        inBlockComment = false;
      } else {
        out += raw[i++];
      }
      continue;
    }
    if (inTripleString) {
      if (raw.startsWith('"""', i)) {
        out += '"""';
        i += 3;
        inTripleString = false;
      } else {
        out += raw[i++];
      }
      continue;
    }

    // Comments
    if (raw[i] === '/' && raw[i + 1] === '/') {
      const nl = raw.indexOf('\n', i);
      if (nl === -1) {
        out += raw.slice(i);
        break;
      }
      out += raw.slice(i, nl + 1);
      i = nl + 1;
      continue;
    }
    if (raw[i] === '/' && raw[i + 1] === '*') {
      out += '/*';
      i += 2;
      inBlockComment = true;
      continue;
    }

    // Triple-quoted strings
    if (raw.startsWith('"""', i)) {
      out += '"""';
      i += 3;
      inTripleString = true;
      continue;
    }

    // Prefixed or standard string literals (`"`, `c"`, `b"`, `f"`)
    if (
      raw[i] === '"' ||
      ((raw[i] === 'c' || raw[i] === 'b' || raw[i] === 'f') &&
        raw[i + 1] === '"' &&
        (i === 0 || !isIdentChar(raw[i - 1])))
    ) {
      if (raw[i] !== '"') {
        out += raw[i++];
      }
      out += raw[i++]; // opening "
      while (i < n) {
        if (raw[i] === '\\' && i + 1 < n) {
          out += raw[i] + raw[i + 1];
          i += 2;
          continue;
        }
        const ch = raw[i++];
        out += ch;
        if (ch === '"' || ch === '\n') break;
      }
      continue;
    }

    // Byte char literals (`b'x'`)
    if (raw[i] === 'b' && raw[i + 1] === "'" && (i === 0 || !isIdentChar(raw[i - 1]))) {
      out += "b'";
      i += 2;
      while (i < n) {
        if (raw[i] === '\\' && i + 1 < n) {
          out += raw[i] + raw[i + 1];
          i += 2;
          continue;
        }
        const ch = raw[i++];
        out += ch;
        if (ch === "'" || ch === '\n') break;
      }
      continue;
    }

    if (mode === 'math') {
      // `proof fn` -> `Theorem`
      if (raw.startsWith('proof', i) && (i === 0 || !isIdentChar(raw[i - 1]))) {
        const afterProof = i + 5;
        if (afterProof < n && !isIdentChar(raw[afterProof])) {
          let ws = afterProof;
          while (ws < n && (raw[ws] === ' ' || raw[ws] === '\t')) ws++;
          if (ws > afterProof && raw.startsWith('fn', ws) && !isIdentChar(raw[ws + 2])) {
            out += 'Theorem';
            i = ws + 2;
            continue;
          }
        }
      }

      // Identifiers / contract keywords
      if (isIdentStart(raw[i])) {
        let j = i + 1;
        while (j < n && isIdentChar(raw[j])) j++;
        const word = raw.slice(i, j);
        const mapped = MATH_KEYWORD_MAP[word];
        out += mapped ? mapped.glyph : word;
        i = j;
        continue;
      }

      // Multi-char math operators (longest match first)
      let opMatched = false;
      for (const [asciiOp, mathGlyph] of MATH_OP_RULES) {
        if (raw.startsWith(asciiOp, i)) {
          out += mathGlyph;
          i += asciiOp.length;
          opMatched = true;
          break;
        }
      }
      if (opMatched) continue;

      // Logical negation `!` before ident or `(` (never macro `foo!(` or `as!(` or `!=`)
      if (
        raw[i] === '!' &&
        raw[i + 1] !== '=' &&
        (isIdentStart(raw[i + 1]) || raw[i + 1] === '(') &&
        (i === 0 || (!isIdentChar(raw[i - 1]) && raw[i - 1] !== ')' && raw[i - 1] !== ']'))
      ) {
        out += '¬';
        i += 1;
        continue;
      }

      out += raw[i++];
    } else {
      // mode === 'programming': reverse mathematical symbols -> canonical Taut ASCII syntax
      if (
        raw.startsWith('Theorem', i) &&
        (i === 0 || !isIdentChar(raw[i - 1])) &&
        !isIdentChar(raw[i + 7])
      ) {
        out += 'proof fn';
        i += 7;
        continue;
      }

      let symMatched = false;
      for (const rule of PROG_SYMBOL_RULES) {
        if (raw.startsWith(rule.sym, i)) {
          out += rule.rep;
          const nextCh = raw[i + rule.sym.length];
          if (rule.wordSpace && isIdentChar(nextCh)) {
            out += ' ';
          }
          i += rule.sym.length;
          symMatched = true;
          break;
        }
      }
      if (symMatched) continue;

      out += raw[i++];
    }
  }

  return out;
}

/**
 * Non-destructive in-editor decoration scanner for VS Code (`default` / `math` / `programming`).
 * NEVER modifies source text on disk. Respects `options.excludeLine` (active cursor line)
 * and scopes `"math"` overlays strictly to contract clauses, `proof fn`, `proof { ... }`,
 * `assert ... by { ... }`, and `calc { ... }`, skipping strings, comments, and imperative `=`.
 */
function computeProofStyleDecorations(sourceText, style, options = {}) {
  const mode = normalizeProofDisplayStyle(style);
  if (mode === 'default') {
    return [];
  }
  const src = String(sourceText == null ? '' : sourceText);
  if (!src) return [];

  const excludeLine = typeof options.excludeLine === 'number' ? options.excludeLine : -1;
  const lines = src.split(/\r?\n/);
  const decos = [];

  let inBlockComment = false;
  let inTripleString = false;
  let braceDepth = 0;

  // Proof-scope state (used in `"math"` mode)
  let pendingProofFn = false;
  let proofFnDepth = -1; // brace depth where `proof fn` body opened
  const proofBlockDepths = []; // stack of brace depths where `proof {` / `by {` / `calc {` opened
  let pendingProofBrace = false; // saw `proof` / `by` / `calc` expecting `{`
  let inContractClause = false;
  let clauseParenDepth = 0;
  let clauseExpectsMore = false;

  const isInProofScope = () => proofFnDepth >= 0 || proofBlockDepths.length > 0;

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    const line = lines[lineIdx];
    const n = line.length;
    const emitLine = lineIdx !== excludeLine;

    // Single-line contract clauses (`requires`, `ensures`, `invariant`, `decreases`, `where`, `assert`)
    // end at newline unless parens are still open or the previous line ended with a continuation operator.
    if (inContractClause && clauseParenDepth === 0 && !clauseExpectsMore) {
      inContractClause = false;
    }
    clauseExpectsMore = false;

    let i = 0;
    while (i < n) {
      if (inBlockComment) {
        const end = line.indexOf('*/', i);
        if (end === -1) break;
        i = end + 2;
        inBlockComment = false;
        continue;
      }
      if (inTripleString) {
        const end = line.indexOf('"""', i);
        if (end === -1) break;
        i = end + 3;
        inTripleString = false;
        continue;
      }

      const ch = line[i];

      // Whitespace
      if (ch === ' ' || ch === '\t') {
        i++;
        continue;
      }

      // Line comment
      if (ch === '/' && line[i + 1] === '/') {
        break;
      }
      // Block comment
      if (ch === '/' && line[i + 1] === '*') {
        inBlockComment = true;
        i += 2;
        continue;
      }
      // Triple string
      if (line.startsWith('"""', i)) {
        inTripleString = true;
        i += 3;
        continue;
      }
      // String literal
      if (
        ch === '"' ||
        ((ch === 'c' || ch === 'b' || ch === 'f') &&
          line[i + 1] === '"' &&
          (i === 0 || !isIdentChar(line[i - 1])))
      ) {
        if (ch !== '"') i++;
        i++; // skip opening "
        while (i < n) {
          if (line[i] === '\\' && i + 1 < n) {
            i += 2;
            continue;
          }
          if (line[i++] === '"') break;
        }
        continue;
      }
      // Byte char literal
      if (ch === 'b' && line[i + 1] === "'" && (i === 0 || !isIdentChar(line[i - 1]))) {
        i += 2;
        while (i < n) {
          if (line[i] === '\\' && i + 1 < n) {
            i += 2;
            continue;
          }
          if (line[i++] === "'") break;
        }
        continue;
      }

      if (mode === 'programming') {
        // Whole-word `Theorem` -> `proof fn`
        if (
          line.startsWith('Theorem', i) &&
          (i === 0 || !isIdentChar(line[i - 1])) &&
          !isIdentChar(line[i + 7])
        ) {
          if (emitLine) {
            decos.push({
              line: lineIdx,
              startCol: i,
              endCol: i + 7,
              replacementGlyph: 'proof fn',
              kind: 'keyword',
            });
          }
          i += 7;
          continue;
        }
        let matched = false;
        for (const rule of PROG_SYMBOL_RULES) {
          if (line.startsWith(rule.sym, i)) {
            if (emitLine) {
              decos.push({
                line: lineIdx,
                startCol: i,
                endCol: i + rule.sym.length,
                replacementGlyph: rule.rep,
                kind: rule.kind,
              });
            }
            i += rule.sym.length;
            matched = true;
            break;
          }
        }
        if (matched) continue;
        i++;
        continue;
      }

      // === mode === 'math' ===
      if (ch === '(' || ch === '[') {
        if (inContractClause) clauseParenDepth++;
        i++;
        continue;
      }
      if (ch === ')' || ch === ']') {
        if (inContractClause && clauseParenDepth > 0) clauseParenDepth--;
        i++;
        continue;
      }
      if (ch === '{') {
        if (pendingProofBrace) {
          proofBlockDepths.push(braceDepth);
          pendingProofBrace = false;
          inContractClause = false;
          clauseParenDepth = 0;
        } else if (pendingProofFn && proofFnDepth < 0) {
          proofFnDepth = braceDepth;
          pendingProofFn = false;
          inContractClause = false;
          clauseParenDepth = 0;
        } else if (inContractClause && clauseParenDepth === 0) {
          // Check whether `{` belongs to `forall x T { ... }` / `exists x T { ... }` inside a contract
          // vs opening a function/while body.
          const before = line.slice(0, i);
          if (!/\b(?:forall|exists)\b/.test(before)) {
            inContractClause = false;
          }
        }
        braceDepth++;
        i++;
        continue;
      }
      if (ch === '}') {
        if (braceDepth > 0) braceDepth--;
        if (proofBlockDepths.length > 0 && proofBlockDepths[proofBlockDepths.length - 1] === braceDepth) {
          proofBlockDepths.pop();
        }
        if (proofFnDepth === braceDepth) {
          proofFnDepth = -1;
        }
        i++;
        continue;
      }

      // `proof fn` declaration header
      if (line.startsWith('proof', i) && (i === 0 || !isIdentChar(line[i - 1])) && !isIdentChar(line[i + 5])) {
        let ws = i + 5;
        while (ws < n && (line[ws] === ' ' || line[ws] === '\t')) ws++;
        if (ws > i + 5 && line.startsWith('fn', ws) && !isIdentChar(line[ws + 2])) {
          pendingProofFn = true;
          if (emitLine) {
            decos.push({
              line: lineIdx,
              startCol: i,
              endCol: ws + 2,
              replacementGlyph: 'Theorem',
              kind: 'keyword',
            });
          }
          i = ws + 2;
          continue;
        }
        // `proof {`
        if (ws < n && line[ws] === '{') {
          pendingProofBrace = true;
          i += 5;
          continue;
        }
      }

      // Identifiers & keywords
      if (isIdentStart(ch)) {
        let j = i + 1;
        while (j < n && isIdentChar(line[j])) j++;
        const word = line.slice(i, j);

        if (word === 'calc' || word === 'by') {
          let ws = j;
          while (ws < n && (line[ws] === ' ' || line[ws] === '\t')) ws++;
          if (ws < n && line[ws] === '{') {
            pendingProofBrace = true;
          }
          i = j;
          continue;
        }
        if (word === 'assert' || word === 'where') {
          inContractClause = true;
          clauseParenDepth = 0;
          i = j;
          continue;
        }
        if (word === 'requires' || word === 'ensures' || word === 'invariant' || word === 'decreases') {
          inContractClause = true;
          clauseParenDepth = 0;
          if (emitLine) {
            const m = MATH_KEYWORD_MAP[word];
            decos.push({
              line: lineIdx,
              startCol: i,
              endCol: j,
              replacementGlyph: m.glyph,
              kind: m.kind,
            });
          }
          i = j;
          continue;
        }
        if ((word === 'forall' || word === 'exists') && (inContractClause || isInProofScope() || pendingProofFn)) {
          if (emitLine) {
            const m = MATH_KEYWORD_MAP[word];
            decos.push({
              line: lineIdx,
              startCol: i,
              endCol: j,
              replacementGlyph: m.glyph,
              kind: m.kind,
            });
          }
          i = j;
          continue;
        }
        i = j;
        continue;
      }

      const activeScope = inContractClause || isInProofScope();
      if (activeScope) {
        let opMatched = false;
        for (const [asciiOp, mathGlyph] of MATH_OP_RULES) {
          if (line.startsWith(asciiOp, i)) {
            if (emitLine) {
              decos.push({
                line: lineIdx,
                startCol: i,
                endCol: i + asciiOp.length,
                replacementGlyph: mathGlyph,
                kind: 'operator',
              });
            }
            // If a contract clause line ends with a logical operator, continue onto next line
            const rest = line.slice(i + asciiOp.length).trim();
            if (inContractClause && (rest === '' || rest.startsWith('//'))) {
              clauseExpectsMore = true;
            }
            i += asciiOp.length;
            opMatched = true;
            break;
          }
        }
        if (opMatched) continue;

        if (
          ch === '!' &&
          line[i + 1] !== '=' &&
          (isIdentStart(line[i + 1]) || line[i + 1] === '(') &&
          (i === 0 || (!isIdentChar(line[i - 1]) && line[i - 1] !== ')' && line[i - 1] !== ']'))
        ) {
          if (emitLine) {
            decos.push({
              line: lineIdx,
              startCol: i,
              endCol: i + 1,
              replacementGlyph: '¬',
              kind: 'operator',
            });
          }
          i++;
          continue;
        }
      }

      i++;
    }
  }

  return decos;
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

function renderProofGoalsHtml(resp, style = 'default') {
  const mode = normalizeProofDisplayStyle(style);
  const turnstile = mode === 'programming' ? 'ensures:' : '⊢';
  const fmt = (s) => formatProofText(s, mode);
  const nonce = 'tautProofViewNonce1';
  const csp = `<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';">`;

  const btnStyle = (active) =>
    active
      ? 'padding:3px 9px;border-radius:4px;font-size:11px;font-weight:600;cursor:pointer;border:1px solid var(--vscode-button-background,#0e639c);background:var(--vscode-button-background,#0e639c);color:var(--vscode-button-foreground,#fff);'
      : 'padding:3px 9px;border-radius:4px;font-size:11px;cursor:pointer;border:1px solid var(--vscode-panel-border,#444);background:transparent;color:var(--vscode-foreground);opacity:0.85;';

  const styleBar = `<div role="toolbar" aria-label="Proof display style" style="display:flex;align-items:center;gap:6px;flex-wrap:wrap;margin-bottom:10px;padding-bottom:8px;border-bottom:1px solid var(--vscode-panel-border,#333);">
      <span style="font-size:11px;opacity:0.75;margin-right:2px;">Style:</span>
      <button type="button" data-proof-style="default" aria-pressed="${mode === 'default'}" style="${btnStyle(mode === 'default')}">Default</button>
      <button type="button" data-proof-style="math" aria-pressed="${mode === 'math'}" style="${btnStyle(mode === 'math')}">Math (∀ ⊢ ⇒)</button>
      <button type="button" data-proof-style="programming" aria-pressed="${mode === 'programming'}" style="${btnStyle(mode === 'programming')}">Programming (forall / =&gt;)</button>
    </div>`;

  const interactiveScript = `<script nonce="${nonce}">
    (function () {
      const vscodeApi = typeof acquireVsCodeApi === 'function' ? acquireVsCodeApi() : null;
      document.querySelectorAll('[data-proof-style]').forEach(function (btn) {
        btn.addEventListener('click', function () {
          const next = btn.getAttribute('data-proof-style');
          if (vscodeApi && next) {
            vscodeApi.postMessage({ type: 'setProofStyle', style: next });
          }
        });
      });
    })();
  </script>`;

  if (!resp || !resp.inProof) {
    return `<!DOCTYPE html><html><head>${csp}</head><body style="font-family:var(--vscode-font-family);color:var(--vscode-foreground);padding:12px;">
      ${styleBar}
      <h3 style="margin:0 0 8px 0;">Taut Layer-3 Proof Goals</h3>
      <p style="opacity:0.75;">Place your cursor inside a <code>proof fn</code>, <code>proof { ... }</code>, <code>assert ... by { ... }</code>, or <code>calc { ... }</code> block to inspect live hypotheses, open goals (<code>${escapeHtml(turnstile)}</code>), step history, and kernel status.</p>
      ${interactiveScript}
    </body></html>`;
  }

  const status = String(resp.status || 'open');
  const isProved = status === 'proved';
  const isError = status === 'error' || status === 'refuted';
  const isWarning = status === 'unfinished' || Boolean(resp.hasSorry) || Boolean(resp.transitivelyTainted);
  const badgeColor = isProved
    ? 'var(--vscode-testing-iconPassed, #2ea043)'
    : isError
      ? 'var(--vscode-errorForeground, #f85149)'
      : isWarning
        ? 'var(--vscode-editorWarning-foreground, #cca700)'
        : 'var(--vscode-editorInfo-foreground, #3794ff)';

  const rawGoals = Array.isArray(resp.goals) ? resp.goals : [];
  const outstandingGoals = Array.isArray(resp.outstandingGoals) ? resp.outstandingGoals : null;
  const openCount = outstandingGoals ? outstandingGoals.length : rawGoals.length;

  const badgeLabel = isProved
    ? 'Q.E.D. (Kernel Verified)'
    : status === 'refuted'
      ? 'Refuted'
      : status === 'error'
        ? 'Tactic Error'
        : status === 'pinned'
          ? 'Lean Pinned'
          : `Open Goals (${openCount})`;

  const stepIdx = typeof resp.activeStepIndex === 'number' && resp.activeStepIndex >= 0
    ? resp.activeStepIndex
    : typeof resp.stepIndex === 'number'
      ? resp.stepIndex
      : null;
  const stepInfo = stepIdx !== null
    ? ` · after step #${stepIdx + 1}${resp.stepTactic ? ` (${resp.stepTactic})` : ''}`
    : resp.branch
      ? ` · branch: ${resp.branch}`
      : ' · live proof state';

  const statusPills = [];
  if (resp.depKernelReplayed) {
    statusPills.push('<span style="padding:1px 7px;border-radius:999px;font-size:10px;border:1px solid #2ea043;color:#2ea043;">DepKernel Replayed</span>');
  }
  if (resp.hasSorry) {
    statusPills.push('<span style="padding:1px 7px;border-radius:999px;font-size:10px;border:1px solid #f85149;color:#f85149;">sorry() Tainted</span>');
  } else if (resp.transitivelyTainted) {
    statusPills.push('<span style="padding:1px 7px;border-radius:999px;font-size:10px;border:1px solid #cca700;color:#cca700;">Transitively Tainted</span>');
  }
  if (resp.pinTarget) {
    statusPills.push(`<span style="padding:1px 7px;border-radius:999px;font-size:10px;border:1px solid #3794ff;color:#3794ff;">@verify.lean: ${escapeHtml(fmt(resp.pinTarget))}</span>`);
  }

  const errorBlock = resp.error
    ? `<div style="margin:10px 0;padding:8px 10px;border-left:3px solid var(--vscode-errorForeground,#f85149);background:rgba(248,81,73,0.1);font-family:var(--vscode-editor-font-family);font-size:12px;">${escapeHtml(fmt(resp.error))}</div>`
    : '';

  // Top-level hypotheses (from `CursorProofGoals.hypotheses`)
  const topHyps = Array.isArray(resp.hypotheses) ? resp.hypotheses : [];
  const topHypsBlock = topHyps.length > 0
    ? `<div style="margin-top:10px;padding:8px 10px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:12px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:4px;">Hypotheses (${topHyps.length})</div>
        ${topHyps.map((h) => {
          const propTxt = fmt(h.prop != null ? h.prop : h.predicate != null ? h.predicate : h.ty || '');
          const kindTag = h.kind ? ` <span style="opacity:0.55;font-size:11px;">(${escapeHtml(h.kind)})</span>` : '';
          return `<div>${h.name ? `<span style="color:var(--vscode-symbolIcon-variableForeground,#9cdcfe);">${escapeHtml(h.name)}</span> : ` : ''}<span>${escapeHtml(propTxt)}</span>${kindTag}</div>`;
        }).join('')}
      </div>`
    : '';

  // Branch assumptions (`CursorProofGoals.branchAssumptions`)
  const branchAssumps = Array.isArray(resp.branchAssumptions) ? resp.branchAssumptions : [];
  const branchBlock = branchAssumps.length > 0
    ? `<div style="margin-top:8px;padding:8px 10px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:12px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:4px;">Branch Assumptions</div>
        ${branchAssumps.map((a) => `<div>• ${escapeHtml(fmt(a))}</div>`).join('')}
      </div>`
    : '';

  // Goals list (handles both `CursorProofGoals` and legacy `{ hyps, target }` shape)
  const displayGoals = outstandingGoals && outstandingGoals.length > 0 ? outstandingGoals : rawGoals;
  let goalsHtml = '';
  if ((displayGoals.length === 0 || (outstandingGoals && outstandingGoals.length === 0)) && isProved) {
    const provedDetails = rawGoals.length > 0
      ? `<div style="margin-top:6px;font-family:var(--vscode-editor-font-family);font-size:12px;opacity:0.85;">${rawGoals.map((g) => `<div>${escapeHtml(turnstile)} ${escapeHtml(fmt(g.specializedTarget || g.target || ''))}</div>`).join('')}</div>`
      : '';
    goalsHtml = `<div style="margin-top:12px;padding:10px 12px;border-radius:6px;border:1px solid ${badgeColor};font-weight:600;color:${badgeColor};">✓ No goals remaining — Q.E.D.${provedDetails}</div>`;
  } else {
    goalsHtml = displayGoals.map((g, i) => {
      const hyps = Array.isArray(g.hyps) ? g.hyps : [];
      const hypsHtml = hyps.length === 0
        ? (topHyps.length > 0 ? '' : '<div style="opacity:0.6;font-style:italic;">(no local hypotheses)</div>')
        : hyps.map((h) => `<div><span style="color:var(--vscode-symbolIcon-variableForeground,#9cdcfe);">${escapeHtml(h.name)}</span> : <span>${escapeHtml(fmt(h.ty != null ? h.ty : h.prop || ''))}</span></div>`).join('');
      const targetText = fmt(g.specializedTarget || g.target || '');
      const kindLabel = g.kind ? ` · ${escapeHtml(fmt(g.kind))}` : '';
      const statusLabel = g.status ? ` [${escapeHtml(g.status)}]` : '';
      const reasonHtml = g.reason ? `<div style="margin-top:4px;font-size:11px;opacity:0.8;">${escapeHtml(fmt(g.reason))}</div>` : '';
      return `<div style="margin-top:10px;padding:10px 12px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:13px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:6px;">Goal #${i + 1}${kindLabel}${statusLabel}</div>
        ${hypsHtml}
        <div style="margin-top:6px;padding-top:6px;border-top:1px dashed var(--vscode-panel-border,#444);font-weight:600;">${escapeHtml(turnstile)} ${escapeHtml(targetText)}</div>
        ${reasonHtml}
      </div>`;
    }).join('');
  }

  // Suggested tactics (`CursorProofGoals.suggestedTactics`)
  const suggested = Array.isArray(resp.suggestedTactics) ? resp.suggestedTactics : [];
  const suggestedBlock = suggested.length > 0
    ? `<div style="margin-top:10px;font-size:12px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:4px;">Suggested Tactics (D-85)</div>
        <div style="display:flex;flex-wrap:wrap;gap:5px;">
          ${suggested.map((t) => `<code style="padding:2px 6px;border-radius:4px;border:1px solid var(--vscode-panel-border,#444);font-size:11px;">${escapeHtml(t)}</code>`).join('')}
        </div>
      </div>`
    : '';

  // Step history (`CursorProofGoals.stepHistory`)
  const stepHistory = Array.isArray(resp.stepHistory) ? resp.stepHistory : [];
  const stepHistoryBlock = stepHistory.length > 0
    ? `<div style="margin-top:10px;padding:8px 10px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:12px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:4px;">Step History (${stepHistory.length})</div>
        ${stepHistory.map((sh) => {
          const stMark = sh.status === 'proved' ? '✓' : sh.status === 'failed' ? '✗' : '•';
          const rule = sh.kernelRule ? ` <span style="opacity:0.65;">[${escapeHtml(sh.kernelRule)}]</span>` : '';
          return `<div style="margin-bottom:4px;">${stMark} <strong>${escapeHtml(sh.tactic || '')}</strong>${rule}: <span>${escapeHtml(fmt(sh.goalBefore || ''))}</span> → <span>${escapeHtml(fmt(sh.goalAfter || ''))}</span></div>`;
        }).join('')}
      </div>`
    : '';

  // Calc edges (`CursorProofGoals.calcEdges`)
  const calcEdges = Array.isArray(resp.calcEdges) ? resp.calcEdges : [];
  const calcBlock = calcEdges.length > 0
    ? `<div style="margin-top:10px;padding:8px 10px;border-radius:6px;border:1px solid var(--vscode-panel-border,#333);font-family:var(--vscode-editor-font-family);font-size:12px;">
        <div style="font-size:11px;opacity:0.7;margin-bottom:4px;">Calc Chain (${calcEdges.length})</div>
        ${calcEdges.map((ce) => {
          const stMark = ce.status === 'proved' ? '✓' : '✗';
          const opDisp = fmt(ce.op || '==');
          return `<div style="margin-bottom:3px;">${stMark} ${escapeHtml(fmt(ce.lhs || ''))} ${escapeHtml(opDisp)} ${escapeHtml(fmt(ce.rhs || ''))} <span style="opacity:0.7;">: ${escapeHtml(ce.justification || '')}</span>${ce.reason ? ` <span style="color:#f85149;">(${escapeHtml(fmt(ce.reason))})</span>` : ''}</div>`;
        }).join('')}
      </div>`
    : '';

  return `<!DOCTYPE html><html><head>${csp}</head><body style="font-family:var(--vscode-font-family);color:var(--vscode-foreground);padding:12px;line-height:1.45;">
    ${styleBar}
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;">
      <h3 style="margin:0;"><code>${escapeHtml(resp.theorem || 'proof')}</code><span style="font-weight:400;font-size:12px;opacity:0.75;">${escapeHtml(stepInfo)}</span></h3>
      <span style="padding:2px 8px;border-radius:999px;font-size:11px;font-weight:600;border:1px solid ${badgeColor};color:${badgeColor};">${escapeHtml(badgeLabel)}</span>
    </div>
    ${statusPills.length > 0 ? `<div style="display:flex;gap:6px;flex-wrap:wrap;margin-top:6px;">${statusPills.join('')}</div>` : ''}
    ${resp.goalType ? `<div style="margin-top:6px;font-family:var(--vscode-editor-font-family);font-size:12px;opacity:0.85;">Statement: <code>${escapeHtml(fmt(resp.goalType))}</code></div>` : ''}
    ${errorBlock}
    ${topHypsBlock}
    ${branchBlock}
    ${goalsHtml}
    ${suggestedBlock}
    ${stepHistoryBlock}
    ${calcBlock}
    ${interactiveScript}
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

  try {
    const watcher = await startClient(vscode, outputChannel);
    context.subscriptions.push(watcher);
  } catch (err) {
    outputChannel.appendLine(
      `[taut] Language Server unavailable (proof display & commands remain active): ${err && err.message ? err.message : String(err)}`
    );
  }

  setupTestController(vscode, context, outputChannel);

  function getActiveProofDisplayStyle() {
    return normalizeProofDisplayStyle(
      vscode.workspace.getConfiguration('taut').get('proofDisplay.style', 'default')
    );
  }

  const proofStyleDecoTypes = {
    clause: vscode.window.createTextEditorDecorationType({
      textDecoration: 'none; display: none',
      before: {
        color: new vscode.ThemeColor('symbolIcon.keywordForeground'),
        fontWeight: '600',
      },
    }),
    keyword: vscode.window.createTextEditorDecorationType({
      textDecoration: 'none; display: none',
      before: {
        color: new vscode.ThemeColor('symbolIcon.classForeground'),
        fontWeight: '600',
      },
    }),
    quantifier: vscode.window.createTextEditorDecorationType({
      textDecoration: 'none; display: none',
      before: {
        color: new vscode.ThemeColor('symbolIcon.operatorForeground'),
        fontWeight: '600',
      },
    }),
    operator: vscode.window.createTextEditorDecorationType({
      textDecoration: 'none; display: none',
      before: {
        color: new vscode.ThemeColor('symbolIcon.operatorForeground'),
      },
    }),
  };
  context.subscriptions.push(
    proofStyleDecoTypes.clause,
    proofStyleDecoTypes.keyword,
    proofStyleDecoTypes.quantifier,
    proofStyleDecoTypes.operator
  );

  const proofStyleStatusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Right, 100);
  proofStyleStatusBar.command = 'taut.switchProofDisplayStyle';
  context.subscriptions.push(proofStyleStatusBar);

  function updateProofStyleStatusBar(editor) {
    const style = getActiveProofDisplayStyle();
    proofStyleStatusBar.text = getProofDisplayStatusLabel(style);
    proofStyleStatusBar.tooltip = `Taut Proof Display Style: ${style} (click or press Cmd/Ctrl+Alt+M to switch between Default / Math / Programming)`;
    if (editor && editor.document && editor.document.languageId === 'taut') {
      proofStyleStatusBar.show();
    } else {
      proofStyleStatusBar.hide();
    }
  }

  function refreshProofStyleDecorations(editor) {
    if (!editor || !editor.document || editor.document.languageId !== 'taut') {
      return;
    }
    const style = getActiveProofDisplayStyle();
    const excludeLine = editor.selection && editor.selection.active ? editor.selection.active.line : -1;
    const spans = computeProofStyleDecorations(editor.document.getText(), style, { excludeLine });
    const buckets = { clause: [], keyword: [], quantifier: [], operator: [] };
    for (const sp of spans) {
      const bucket = buckets[sp.kind] || buckets.operator;
      bucket.push({
        range: new vscode.Range(
          new vscode.Position(sp.line, sp.startCol),
          new vscode.Position(sp.line, sp.endCol)
        ),
        renderOptions: {
          before: { contentText: sp.replacementGlyph },
        },
      });
    }
    editor.setDecorations(proofStyleDecoTypes.clause, buckets.clause);
    editor.setDecorations(proofStyleDecoTypes.keyword, buckets.keyword);
    editor.setDecorations(proofStyleDecoTypes.quantifier, buckets.quantifier);
    editor.setDecorations(proofStyleDecoTypes.operator, buckets.operator);
  }

  function refreshAllVisibleProofDecorations() {
    for (const ed of vscode.window.visibleTextEditors || []) {
      if (ed && ed.document && ed.document.languageId === 'taut') {
        refreshProofStyleDecorations(ed);
      }
    }
    updateProofStyleStatusBar(vscode.window.activeTextEditor);
  }

  let lastProofGoalsResp = null;

  async function applyProofDisplayStyle(nextStyle) {
    const norm = normalizeProofDisplayStyle(nextStyle);
    const cfg = vscode.workspace.getConfiguration('taut');
    const target = vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
      ? vscode.ConfigurationTarget.Workspace
      : vscode.ConfigurationTarget.Global;
    await cfg.update('proofDisplay.style', norm, target);
    refreshAllVisibleProofDecorations();
    if (proofGoalsPanel) {
      proofGoalsPanel.webview.html = renderProofGoalsHtml(lastProofGoalsResp, norm);
    }
  }

  const switchProofStyleCmd = vscode.commands.registerCommand('taut.switchProofDisplayStyle', async (styleArg) => {
    if (typeof styleArg === 'string' && PROOF_DISPLAY_STYLES.includes(styleArg.trim().toLowerCase())) {
      await applyProofDisplayStyle(styleArg);
      return;
    }
    const cur = getActiveProofDisplayStyle();
    const picked = await vscode.window.showQuickPick(
      [
        {
          label: `${cur === 'default' ? '$(check) ' : ''}Default`,
          description: 'Direct source display (no overlays)',
          detail: 'Displays raw Taut syntax verbatim: requires, ensures, forall, =>, &&, <=',
          value: 'default',
        },
        {
          label: `${cur === 'math' ? '$(check) ' : ''}Math (∀ ⊢ ⇒)`,
          description: 'Mathematical proof notation (non-destructive overlay)',
          detail: 'Renders requires → ⊩, ensures → ⊢, invariant → □, decreases → ↓, proof fn → Theorem, forall → ∀, => → ⇒',
          value: 'math',
        },
        {
          label: `${cur === 'programming' ? '$(check) ' : ''}Programming (forall / =>)`,
          description: 'ASCII programming syntax (converts math symbols back)',
          detail: 'Renders ⊩ → requires, ⊢ → ensures, ∀ → forall, ∃ → exists, ⇒ → =>, ∧ → &&, ≤ → <=',
          value: 'programming',
        },
      ],
      {
        title: 'Taut: Select Proof Display Style',
        placeHolder: `Current style: ${cur} (cursor line always reveals raw source)`,
      }
    );
    if (picked && picked.value) {
      await applyProofDisplayStyle(picked.value);
    }
  });
  context.subscriptions.push(switchProofStyleCmd);

  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration((ev) => {
      if (ev.affectsConfiguration('taut.proofDisplay.style')) {
        refreshAllVisibleProofDecorations();
        if (proofGoalsPanel) {
          proofGoalsPanel.webview.html = renderProofGoalsHtml(lastProofGoalsResp, getActiveProofDisplayStyle());
        }
      }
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
      lastProofGoalsResp = resp;
      if (proofGoalsPanel) {
        proofGoalsPanel.webview.html = renderProofGoalsHtml(resp, getActiveProofDisplayStyle());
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
        { enableScripts: true, retainContextWhenHidden: true }
      );
      proofGoalsPanel.webview.onDidReceiveMessage(
        async (msg) => {
          if (msg && msg.type === 'setProofStyle' && typeof msg.style === 'string') {
            await applyProofDisplayStyle(msg.style);
          }
        },
        null,
        context.subscriptions
      );
      proofGoalsPanel.onDidDispose(() => {
        proofGoalsPanel = null;
      }, null, context.subscriptions);
    } else {
      proofGoalsPanel.reveal(vscode.ViewColumn.Beside, true);
    }
    proofGoalsPanel.webview.html = renderProofGoalsHtml(lastProofGoalsResp, getActiveProofDisplayStyle());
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
        refreshProofStyleDecorations(ev.textEditor);
      }
    }),
    vscode.window.onDidChangeActiveTextEditor((ed) => {
      updateProofStyleStatusBar(ed);
      if (ed && ed.document.languageId === 'taut') {
        scheduleRefreshProofGoals(ed);
        refreshCounterexampleDecorations(ed);
        refreshProofStyleDecorations(ed);
      }
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      const ed = vscode.window.activeTextEditor;
      if (ed && ev.document === ed.document && ed.document.languageId === 'taut') {
        scheduleRefreshProofGoals(ed);
        refreshProofStyleDecorations(ed);
      }
    })
  );
  refreshCounterexampleDecorations(vscode.window.activeTextEditor);
  refreshAllVisibleProofDecorations();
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
  normalizeProofDisplayStyle,
  getProofDisplayStatusLabel,
  formatProofText,
  computeProofStyleDecorations,
  renderProofGoalsHtml,
  formatCounterexampleHint,
};
