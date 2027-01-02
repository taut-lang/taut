'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawn, execFileSync } = require('node:child_process');

const EXT_DIR = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(EXT_DIR, '..', '..');

function findTautBin() {
  if (process.env.TAUT_BIN && fs.existsSync(process.env.TAUT_BIN)) {
    return process.env.TAUT_BIN;
  }
  const exe = process.platform === 'win32' ? '.exe' : '';
  const candidates = [`target/release/taut${exe}`, `target/debug/taut${exe}`]
    .map((rel) => path.join(REPO_ROOT, rel))
    .filter((p) => fs.existsSync(p))
    .sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
  if (candidates.length > 0) {
    return candidates[0];
  }
  throw new Error('Could not find compiled `taut` binary under target/release or target/debug');
}

function encodeRpc(obj) {
  const body = Buffer.from(JSON.stringify(obj), 'utf8');
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'ascii'), body]);
}

function createRpcClient(binPath) {
  const child = spawn(binPath, ['lsp'], { stdio: ['pipe', 'pipe', 'pipe'] });
  let buffer = Buffer.alloc(0);
  const listeners = [];

  child.stdout.on('data', (chunk) => {
    buffer = Buffer.concat([buffer, chunk]);
    while (true) {
      const headerEnd = buffer.indexOf('\r\n\r\n');
      if (headerEnd === -1) break;
      const header = buffer.slice(0, headerEnd).toString('ascii');
      const m = /Content-Length:\s*(\d+)/i.exec(header);
      if (!m) break;
      const len = Number(m[1]);
      const total = headerEnd + 4 + len;
      if (buffer.length < total) break;
      const body = buffer.slice(headerEnd + 4, total).toString('utf8');
      buffer = buffer.slice(total);
      const msg = JSON.parse(body);
      for (let i = 0; i < listeners.length; i++) {
        if (listeners[i].pred(msg)) {
          const hit = listeners.splice(i, 1)[0];
          hit.resolve(msg);
          break;
        }
      }
    }
  });

  function waitFor(pred, timeoutMs = 15000) {
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('Timed out waiting for LSP message')), timeoutMs);
      listeners.push({
        pred,
        resolve: (msg) => {
          clearTimeout(timer);
          resolve(msg);
        },
      });
    });
  }

  function send(msg) {
    child.stdin.write(encodeRpc(msg));
  }

  return { child, send, waitFor };
}

test('manifest, language configuration, and TextMate grammar are valid JSON', () => {
  const pkg = JSON.parse(fs.readFileSync(path.join(EXT_DIR, 'package.json'), 'utf8'));
  assert.equal(pkg.name, 'taut-language');
  assert.equal(pkg.contributes.languages[0].extensions[0], '.taut');

  const langCfg = JSON.parse(fs.readFileSync(path.join(EXT_DIR, 'language-configuration.json'), 'utf8'));
  assert.equal(langCfg.comments.lineComment, '//');

  const grammar = JSON.parse(
    fs.readFileSync(path.join(EXT_DIR, 'syntaxes', 'taut.tmLanguage.json'), 'utf8')
  );
  assert.equal(grammar.scopeName, 'source.taut');
  assert.ok(grammar.repository.keywords);
  assert.ok(grammar.repository.types);
  const kwRaw = JSON.stringify(grammar.repository.keywords);
  assert.ok(!kwRaw.includes('implements'), 'dead keyword `implements` must not appear in TextMate grammar');
  assert.ok(!kwRaw.includes('mutate'), 'retired keyword `mutate` (D-65) must not appear in TextMate grammar');
  assert.ok(kwRaw.includes('inout'), 'core keyword `inout` must appear in TextMate grammar');
  const tyRaw = JSON.stringify(grammar.repository.types);
  for (const ty of ['Float16', 'BFloat16', 'Future', 'Weak']) {
    assert.ok(tyRaw.includes(ty), `expected type ${ty} in TextMate grammar`);
  }
  assert.ok(fs.existsSync(path.join(REPO_ROOT, 'editors', 'lldb_taut.py')), 'expected editors/lldb_taut.py');
  assert.ok(fs.existsSync(path.join(REPO_ROOT, 'editors', 'gdb_taut.py')), 'expected editors/gdb_taut.py');
});

test('real Pure-Taut `taut lsp` handles initialize, diagnostics, symbols, hover, definition, formatting & proofGoals', async () => {
  const tautBin = findTautBin();
  const rpc = createRpcClient(tautBin);

  try {
    const initP = rpc.waitFor((m) => m.id === 1);
    rpc.send({ jsonrpc: '2.0', id: 1, method: 'initialize', params: { processId: process.pid, rootUri: null, capabilities: {} } });
    const initResp = await initP;
    assert.ok(
      initResp.result.serverInfo.name === 'taut-lsp-pure' || initResp.result.serverInfo.name === 'taut-lsp',
      `unexpected serverInfo.name: ${initResp.result.serverInfo.name}`
    );
    assert.equal(initResp.result.capabilities.hoverProvider, true);
    assert.equal(initResp.result.capabilities.definitionProvider, true);
    assert.equal(initResp.result.capabilities.documentSymbolProvider, true);
    assert.equal(initResp.result.capabilities.documentFormattingProvider, true);

    rpc.send({ jsonrpc: '2.0', method: 'initialized', params: {} });

    const uri = 'file:///ws/vscode_smoke_sample.taut';
    const text = [
      'pub pure fn add_safe(a int, b int) int',
      '    requires a >= 0 && a <= 100 && b >= 0 && b <= 100',
      '    ensures result >= 0 && result <= 200',
      '{',
      '    a + b',
      '}',
      '',
      'pub pure fn caller(x int) int',
      '    requires x >= 0 && x <= 50',
      '    ensures result >= 0 && result <= 100',
      '{',
      '    add_safe(x, x)',
      '}',
      '',
    ].join('\n');

    const diagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === uri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri, languageId: 'taut', version: 1, text } },
    });
    const diagMsg = await diagP;
    assert.equal(diagMsg.params.diagnostics.length, 0, `expected 0 diagnostics, got: ${JSON.stringify(diagMsg.params.diagnostics)}`);

    // Document symbols
    const symP = rpc.waitFor((m) => m.id === 2);
    rpc.send({ jsonrpc: '2.0', id: 2, method: 'textDocument/documentSymbol', params: { textDocument: { uri } } });
    const symResp = await symP;
    assert.ok(symResp.result.some((s) => s.name === 'add_safe'), 'expected add_safe symbol');
    assert.ok(symResp.result.some((s) => s.name === 'caller'), 'expected caller symbol');

    // Hover over `add_safe` call
    const hoverP = rpc.waitFor((m) => m.id === 3);
    rpc.send({
      jsonrpc: '2.0',
      id: 3,
      method: 'textDocument/hover',
      params: { textDocument: { uri }, position: { line: 11, character: 6 } },
    });
    const hoverResp = await hoverP;
    assert.ok(hoverResp.result && hoverResp.result.contents, 'expected hover result for add_safe');

    // Go to definition on `add_safe` call
    const defP = rpc.waitFor((m) => m.id === 4);
    rpc.send({
      jsonrpc: '2.0',
      id: 4,
      method: 'textDocument/definition',
      params: { textDocument: { uri }, position: { line: 11, character: 6 } },
    });
    const defResp = await defP;
    assert.ok(defResp.result, 'expected definition result for add_safe');

    // Formatting
    const fmtP = rpc.waitFor((m) => m.id === 5);
    rpc.send({
      jsonrpc: '2.0',
      id: 5,
      method: 'textDocument/formatting',
      params: { textDocument: { uri }, options: { tabSize: 4, insertSpaces: true } },
    });
    const fmtResp = await fmtP;
    assert.ok(Array.isArray(fmtResp.result), 'expected formatting edits array');

    // Fail-closed parse diagnostic on malformed source
    const badUri = 'file:///ws/vscode_smoke_bad.taut';
    const badText = 'pub fn broken( {\n';
    const badDiagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === badUri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri: badUri, languageId: 'taut', version: 1, text: badText } },
    });
    const badDiag = await badDiagP;
    assert.ok(badDiag.params.diagnostics.length >= 1, 'expected fail-closed parse diagnostic on malformed source');

    // Layer-3 Live Proof Goal Panel (`taut/proofGoals`) + Webview HTML renderer check
    const proofUri = 'file:///ws/vscode_smoke_proof_goals.taut';
    const proofText = [
      'import std.proof',
      '',
      'pub proof fn add_zero_r(n Int)',
      '    ensures n + 0 == n',
      '{',
      '    induction(n)',
      '    refl()',
      '    rewrite(ih)',
      '    refl()',
      '}',
      '',
    ].join('\n');
    const proofDiagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === proofUri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri: proofUri, languageId: 'taut', version: 1, text: proofText } },
    });
    await proofDiagP;

    const goalP = rpc.waitFor((m) => m.id === 6);
    rpc.send({
      jsonrpc: '2.0',
      id: 6,
      method: 'taut/proofGoals',
      params: { textDocument: { uri: proofUri }, position: { line: 6, character: 4 } },
    });
    const goalResp = await goalP;
    assert.ok(goalResp.result, 'expected taut/proofGoals response');

    const { renderProofGoalsHtml, formatCounterexampleHint } = require('../client.js');
    const sampleHtml = renderProofGoalsHtml({
      inProof: true,
      theorem: 'add_zero_r',
      status: 'proved',
      goals: [],
    });
    assert.ok(sampleHtml.includes('add_zero_r') && sampleHtml.includes('Q.E.D.'), 'completed proof panel should render Q.E.D. badge');

    assert.equal(
      formatCounterexampleHint({ data: { counterexample: { x: '-1', total: '0' } } }),
      '⚡ counterexample: x = -1, total = 0'
    );
    assert.equal(
      formatCounterexampleHint({ message: 'E0414 violated\n= counterexample: qty = 500, avail = 10' }),
      '⚡ counterexample: qty = 500, avail = 10'
    );

    // Zero-dependency VSIX package builder verification
    const tmpVsix = path.join(os.tmpdir(), `taut-vscode-smoke-${process.pid}.vsix`);
    try {
      const out = execFileSync(process.execPath, [path.join(EXT_DIR, 'scripts', 'build_vsix.mjs'), '--out', tmpVsix], {
        encoding: 'utf8',
      });
      assert.ok(out.includes('Built VSIX package'), `unexpected vsix output: ${out}`);
      const buf = fs.readFileSync(tmpVsix);
      assert.equal(buf[0], 0x50); // 'P'
      assert.equal(buf[1], 0x4b); // 'K'
      assert.ok(buf.includes(Buffer.from('[Content_Types].xml')), 'VSIX must contain [Content_Types].xml');
      assert.ok(buf.includes(Buffer.from('extension.vsixmanifest')), 'VSIX must contain extension.vsixmanifest');
      assert.ok(buf.includes(Buffer.from('extension/client.js')), 'VSIX must contain extension/client.js');
    } finally {
      if (fs.existsSync(tmpVsix)) fs.unlinkSync(tmpVsix);
    }

    // Verify `--exact` test filtering on the real Pure-Taut `taut` CLI
    const tmpTestFile = path.join(os.tmpdir(), `taut-exact-filter-${process.pid}.taut`);
    try {
      fs.writeFileSync(tmpTestFile, '@test fn test_one() { assert true }\n@test fn test_one_extra() { assert false }\n');
      const exactOut = execFileSync(
        tautBin,
        ['test', '--backend', 'kova', tmpTestFile, '--filter', 'test_one', '--exact'],
        { encoding: 'utf8' }
      );
      assert.ok(exactOut.includes('1 passed; 0 failed'), `expected --exact to run only test_one: ${exactOut}`);
    } finally {
      if (fs.existsSync(tmpTestFile)) fs.unlinkSync(tmpTestFile);
    }

    // Shutdown + exit
    const shutP = rpc.waitFor((m) => m.id === 7);
    rpc.send({ jsonrpc: '2.0', id: 7, method: 'shutdown', params: null });
    await shutP;
    rpc.send({ jsonrpc: '2.0', method: 'exit', params: null });

    const exitCode = await new Promise((resolve) => rpc.child.once('exit', resolve));
    assert.equal(exitCode, 0);
  } finally {
    if (rpc.child.exitCode === null) {
      rpc.child.kill();
    }
  }
});

test('VS Code client helpers parse test outputs, quote shell args, and discover tests accurately', () => {
  const client = require('../client.js');

  assert.equal(client.shellQuote('plain/path.taut'), 'plain/path.taut');
  if (process.platform !== 'win32') {
    assert.equal(client.shellQuote("my dir/a'b.taut"), "'my dir/a'\\''b.taut'");
    assert.equal(
      client.buildRunCommand('taut', '/tmp/my app.taut', 'kova'),
      "taut run '/tmp/my app.taut' --backend kova"
    );
    assert.equal(
      client.buildTestCommand('taut', '/tmp/a_test.taut', 'test_one', 'auto', true),
      'taut test /tmp/a_test.taut --filter test_one --exact'
    );
  }

  const parsed = client.parseTestOutput(
    [
      '  test alpha ... ok (2.50ms, allocs=3, live=0)',
      '  test beta ... FAILED (assertion failed)',
      '    detail line',
      'test result: FAILED. 1 passed; 1 failed',
    ].join('\n'),
    'FAIL-CLOSED: E0201 boom\n'
  );
  assert.deepEqual(parsed.results.get('alpha'), { passed: true, durationMs: 2.5, message: '' });
  assert.deepEqual(parsed.results.get('beta'), {
    passed: false,
    durationMs: 0,
    message: 'assertion failed\ndetail line',
  });
  assert.equal(parsed.summary, 'test result: FAILED. 1 passed; 1 failed');
  assert.equal(parsed.globalError, 'FAIL-CLOSED: E0201 boom');

  const discovered = client.discoverTestsFallback(
    '// @test fn ignored() {}\n@test fn inline_t() {}\n@test\npub fn multi_t() {}\npub test fn kw_t() {}\n'
  );
  assert.deepEqual(
    discovered.map((t) => t.name),
    ['inline_t', 'multi_t', 'kw_t']
  );
});

test('3-mode Proof Display (default / math / programming): formatProofText, decorations & infoview', () => {
  const pkg = JSON.parse(fs.readFileSync(path.join(EXT_DIR, 'package.json'), 'utf8'));
  const styleProp = pkg.contributes.configuration.properties['taut.proofDisplay.style'];
  assert.deepEqual(styleProp.enum, ['default', 'math', 'programming']);
  assert.equal(styleProp.default, 'default');
  assert.ok(
    pkg.contributes.commands.some((c) => c.command === 'taut.switchProofDisplayStyle'),
    'package.json must register taut.switchProofDisplayStyle command'
  );
  assert.ok(
    pkg.contributes.keybindings.some(
      (k) => k.command === 'taut.switchProofDisplayStyle' && k.mac === 'cmd+alt+m' && k.key === 'ctrl+alt+m'
    ),
    'package.json must bind cmd+alt+m / ctrl+alt+m to taut.switchProofDisplayStyle'
  );

  const {
    normalizeProofDisplayStyle,
    getProofDisplayStatusLabel,
    formatProofText,
    computeProofStyleDecorations,
    renderProofGoalsHtml,
  } = require('../client.js');

  assert.equal(normalizeProofDisplayStyle('math'), 'math');
  assert.equal(normalizeProofDisplayStyle('PROGRAMMING'), 'programming');
  assert.equal(normalizeProofDisplayStyle('invalid'), 'default');
  assert.equal(getProofDisplayStatusLabel('default'), '$(symbol-operator) Taut: Default');
  assert.equal(getProofDisplayStatusLabel('math'), '$(symbol-operator) Taut: Math (∀⊢⇒)');
  assert.equal(getProofDisplayStatusLabel('programming'), '$(symbol-operator) Taut: Code (forall/=>)');

  // 1. `formatProofText` across all 3 modes
  const tautContract = [
    'proof fn trans(a Int, b Int, c Int)',
    '    requires a <= b && b <= c && a != c',
    '    ensures a <= c ==> !(a > c) || exists k Int { k >= 0 -> forall x Int { x == x } }',
    '    invariant a <= c',
    '    decreases c - a',
  ].join('\n');

  assert.equal(formatProofText(tautContract, 'default'), tautContract);

  const mathOut = formatProofText(tautContract, 'math');
  assert.ok(mathOut.includes('Theorem trans(a Int, b Int, c Int)'), `expected Theorem, got: ${mathOut}`);
  assert.ok(mathOut.includes('⊩ a ≤ b ∧ b ≤ c ∧ a ≠ c'), `expected math requires line, got: ${mathOut}`);
  assert.ok(
    mathOut.includes('⊢ a ≤ c ⇒ ¬(a > c) ∨ ∃ k Int { k ≥ 0 → ∀ x Int { x = x } }'),
    `expected math ensures line, got: ${mathOut}`
  );
  assert.ok(mathOut.includes('□ a ≤ c'), `expected math invariant, got: ${mathOut}`);
  assert.ok(mathOut.includes('↓ c - a'), `expected math decreases, got: ${mathOut}`);

  // Reverse math -> programming conversion
  const progOut = formatProofText(mathOut, 'programming');
  assert.ok(progOut.includes('proof fn trans(a Int, b Int, c Int)'), `expected proof fn, got: ${progOut}`);
  assert.ok(progOut.includes('requires a <= b && b <= c && a != c'), `expected ASCII requires, got: ${progOut}`);
  assert.ok(
    progOut.includes('ensures a <= c => !(a > c) || exists k Int { k >= 0 -> forall x Int { x = x } }'),
    `expected ASCII ensures, got: ${progOut}`
  );
  assert.ok(progOut.includes('invariant a <= c'), `expected ASCII invariant, got: ${progOut}`);
  assert.ok(progOut.includes('decreases c - a'), `expected ASCII decreases, got: ${progOut}`);
  assert.equal(formatProofText('⊢ₚ x ≤ y\n⊨ x ≠ z', 'programming'), 'requires x <= y\nensures x != z');

  // Preservation of string literals, comments, and macro `!`
  const withStrings = 'let s = "requires a <= b && !c" // ensures x == y\nassert !ok && double_it!(x) == 2';
  const mathStr = formatProofText(withStrings, 'math');
  assert.ok(mathStr.includes('"requires a <= b && !c"'), 'string literal must never be rewritten');
  assert.ok(mathStr.includes('// ensures x == y'), 'line comment must never be rewritten');
  assert.ok(mathStr.includes('¬ok ∧ double_it!(x) = 2'), `macro ! must stay intact, got: ${mathStr}`);

  const progStr = formatProofText('let s = "∀ x, ⊢ x ≤ y" // ⊩ comment\n⊩ x ≤ y', 'programming');
  assert.ok(progStr.includes('"∀ x, ⊢ x ≤ y"'), 'math inside string literal must stay intact');
  assert.ok(progStr.includes('// ⊩ comment'), 'math inside comment must stay intact');
  assert.ok(progStr.endsWith('requires x <= y'), `code outside string/comment must convert, got: ${progStr}`);

  // 2. `computeProofStyleDecorations` across all 3 modes (scoping, strings/comments, cursor exclusion)
  const sampleFile = [
    'pub pure fn clamped(x int) int',
    '    requires x >= 0 && x <= 100',
    '    ensures result >= 0 => result <= 100',
    '{',
    '    var y = x + 1',
    '    let msg = "requires x <= 0" // ensures y == 1',
    '    assert y >= 1 by {',
    '        linarith()',
    '    }',
    '    y',
    '}',
    '',
    'pub proof fn thm(a Int, b Int)',
    '    requires a <= b',
    '    ensures a != b ==> a < b',
    '{',
    '    proof {',
    '        linarith()',
    '    }',
    '}',
  ].join('\n');

  assert.deepEqual(computeProofStyleDecorations(sampleFile, 'default'), []);

  const mathDecos = computeProofStyleDecorations(sampleFile, 'math');
  // Line 1: requires, >=, &&, <=
  const l1Glyphs = mathDecos.filter((d) => d.line === 1).map((d) => d.replacementGlyph);
  assert.deepEqual(l1Glyphs, ['⊩', '≥', '∧', '≤']);
  // Line 2: ensures, >=, =>, <=
  const l2Glyphs = mathDecos.filter((d) => d.line === 2).map((d) => d.replacementGlyph);
  assert.deepEqual(l2Glyphs, ['⊢', '≥', '⇒', '≤']);
  // Line 4 (`var y = x + 1`): regular imperative assignment MUST have 0 decorations
  assert.equal(mathDecos.filter((d) => d.line === 4).length, 0, 'imperative assignment must not be decorated');
  // Line 5 (string + comment): 0 decorations
  assert.equal(mathDecos.filter((d) => d.line === 5).length, 0, 'strings & comments must not be decorated');
  // Line 6 (`assert y >= 1 by {`): `>=` decorated
  assert.deepEqual(mathDecos.filter((d) => d.line === 6).map((d) => d.replacementGlyph), ['≥']);
  // Line 12 (`pub proof fn thm`): `proof fn` -> `Theorem`
  assert.deepEqual(mathDecos.filter((d) => d.line === 12).map((d) => d.replacementGlyph), ['Theorem']);
  // Line 14 (`ensures a != b ==> a < b`): `⊢`, `≠`, `⇒`
  assert.deepEqual(mathDecos.filter((d) => d.line === 14).map((d) => d.replacementGlyph), ['⊢', '≠', '⇒']);

  // Cursor active-line exclusion reveals raw text automatically
  const exclDecos = computeProofStyleDecorations(sampleFile, 'math', { excludeLine: 1 });
  assert.equal(exclDecos.filter((d) => d.line === 1).length, 0, 'cursor active line must be excluded');
  assert.ok(exclDecos.filter((d) => d.line === 2).length > 0, 'other contract lines remain decorated');

  // Programming mode overlays Unicode math glyphs back to ASCII
  const unicodeDoc = 'Theorem f(x Int)\n    ⊩ x ≤ 10 ∧ x ≠ 0\n    ⊢ ∀ y Int { y ≥ 0 ⇒ x ≤ y }\nlet s = "∀ ⊢"\n';
  const progDecos = computeProofStyleDecorations(unicodeDoc, 'programming', { excludeLine: 0 });
  assert.equal(progDecos.filter((d) => d.line === 0).length, 0, 'excluded line 0 must have 0 overlays');
  assert.deepEqual(
    progDecos.filter((d) => d.line === 1).map((d) => d.replacementGlyph),
    ['requires', '<=', '&&', '!=']
  );
  assert.deepEqual(
    progDecos.filter((d) => d.line === 2).map((d) => d.replacementGlyph),
    ['ensures', 'forall', '>=', '=>', '<=']
  );
  assert.equal(progDecos.filter((d) => d.line === 3).length, 0, 'string literal math glyphs must not be decorated');

  // 3. `renderProofGoalsHtml` across all 3 styles for BOTH `CursorProofGoals` JSON and legacy shape + HTML escaping
  const cursorResp = {
    inProof: true,
    verifierBacked: true,
    theorem: 'nat_add_zero',
    declKind: 'proof_fn',
    status: 'unfinished',
    branch: 'Nat.Succ(k)',
    branchAssumptions: ['n == Nat.Succ(k) && k >= 0'],
    hypotheses: [{ name: 'ih', prop: 'nat_add(k, Nat.Zero) == k', kind: 'ih', line: 5 }],
    goals: [
      {
        id: 0,
        kind: 'ensures',
        target: 'nat_add(n, Nat.Zero) == n',
        specializedTarget: 'nat_add(Nat.Succ(k), Nat.Zero) == Nat.Succ(k)',
        status: 'unfinished',
        reason: 'outstanding <script>alert(1)</script>',
      },
    ],
    outstandingGoals: [
      {
        id: 0,
        kind: 'ensures',
        target: 'nat_add(n, Nat.Zero) == n',
        specializedTarget: 'nat_add(Nat.Succ(k), Nat.Zero) == Nat.Succ(k)',
        status: 'unfinished',
        reason: 'outstanding <script>alert(1)</script>',
      },
    ],
    hasSorry: true,
    transitivelyTainted: false,
    depKernelReplayed: false,
    stepHistory: [
      {
        stepIndex: 0,
        line: 4,
        tactic: 'induction(n)',
        goalBefore: 'nat_add(n, Nat.Zero) == n',
        goalAfter: 'nat_add(Nat.Succ(k), Nat.Zero) == Nat.Succ(k)',
        status: 'applied',
        kernelRule: 'EufUnsat',
        detail: '',
      },
    ],
    calcEdges: [
      {
        edgeIndex: 1,
        line: 6,
        col: 9,
        op: '==',
        lhs: 'a + b',
        rhs: 'b + a',
        justification: 'ring()',
        status: 'proved',
        kernelRule: 'EufUnsat',
        reason: '',
      },
    ],
    suggestedTactics: ['unfold(nat_add)', 'rewrite(ih)', 'rfl()'],
  };

  const htmlDef = renderProofGoalsHtml(cursorResp, 'default');
  assert.ok(htmlDef.includes('data-proof-style="default"'), 'must render style toggle toolbar');
  assert.ok(htmlDef.includes('⊢ nat_add(Nat.Succ(k), Nat.Zero) == Nat.Succ(k)'), 'default uses ⊢ and raw ==');
  assert.ok(htmlDef.includes('sorry() Tainted'), 'must show sorry taint badge');
  assert.ok(htmlDef.includes('unfold(nat_add)'), 'must render suggested tactics');
  assert.ok(htmlDef.includes('induction(n)'), 'must render step history');
  assert.ok(htmlDef.includes('ring()'), 'must render calc chain');
  assert.ok(!htmlDef.includes('<script>alert(1)</script>'), 'HTML escaping must neutralize script injection');
  assert.ok(htmlDef.includes('&lt;script&gt;alert(1)&lt;/script&gt;'), 'escaped text must appear safely');

  const htmlMath = renderProofGoalsHtml(cursorResp, 'math');
  assert.ok(htmlMath.includes('n = Nat.Succ(k) ∧ k ≥ 0'), 'math infoview must format branch assumptions');
  assert.ok(htmlMath.includes('⊢ nat_add(Nat.Succ(k), Nat.Zero) = Nat.Succ(k)'), 'math infoview must format goals');

  const htmlProg = renderProofGoalsHtml(
    {
      ...cursorResp,
      branchAssumptions: ['n == Nat.Succ(k) ∧ k ≥ 0'],
      outstandingGoals: [{ id: 0, kind: 'ensures', target: '∀ x Int { x ≥ 0 ⇒ x == x }', status: 'unfinished' }],
    },
    'programming'
  );
  assert.ok(htmlProg.includes('ensures: forall x Int { x &gt;= 0 =&gt; x == x }'), `programming mode must use ensures: and ASCII ops, got: ${htmlProg}`);
  assert.ok(htmlProg.includes('n == Nat.Succ(k) &amp;&amp; k &gt;= 0'), 'programming mode must format math assumptions back to ASCII');

  // Legacy schema compatibility
  const legacyHtml = renderProofGoalsHtml(
    {
      inProof: true,
      theorem: 'legacy_thm',
      status: 'open',
      stepIndex: 0,
      goalType: 'forall n Int { n >= 0 => n == n }',
      goals: [{ hyps: [{ name: 'h', ty: 'n >= 0' }], target: 'n == n' }],
    },
    'math'
  );
  assert.ok(legacyHtml.includes('legacy_thm') && legacyHtml.includes('∀ n Int { n ≥ 0 ⇒ n = n }'));
  assert.ok(legacyHtml.includes('⊢ n = n'));
});
