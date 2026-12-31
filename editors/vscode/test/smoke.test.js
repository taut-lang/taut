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
