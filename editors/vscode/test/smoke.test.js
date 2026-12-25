'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { spawn } = require('node:child_process');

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

  function waitFor(pred, timeoutMs = 8000) {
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

test('real `taut lsp` process handles initialize, diagnostics, hover, definition, completion, symbols, formatting', async () => {
  const tautBin = findTautBin();
  const rpc = createRpcClient(tautBin);

  try {
    const initP = rpc.waitFor((m) => m.id === 1);
    rpc.send({ jsonrpc: '2.0', id: 1, method: 'initialize', params: { processId: process.pid, rootUri: null, capabilities: {} } });
    const initResp = await initP;
    assert.equal(initResp.result.serverInfo.name, 'taut-lsp');
    assert.equal(initResp.result.capabilities.hoverProvider, true);
    assert.equal(initResp.result.capabilities.definitionProvider, true);

    rpc.send({ jsonrpc: '2.0', method: 'initialized', params: {} });

    const uri = 'file://' + path.join(REPO_ROOT, 'examples', 'web_app', 'main.taut');
    const text = fs.readFileSync(path.join(REPO_ROOT, 'examples', 'web_app', 'main.taut'), 'utf8');

    const diagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === uri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri, languageId: 'taut', version: 1, text } },
    });
    const diagMsg = await diagP;
    assert.equal(diagMsg.params.diagnostics.length, 0, `expected 0 diagnostics for web_app/main.taut, got: ${JSON.stringify(diagMsg.params.diagnostics)}`);

    // Document symbols on web_app/main.taut
    const symP = rpc.waitFor((m) => m.id === 2);
    rpc.send({ jsonrpc: '2.0', id: 2, method: 'textDocument/documentSymbol', params: { textDocument: { uri } } });
    const symResp = await symP;
    assert.ok(symResp.result.some((s) => s.name === 'health_handler'), 'expected health_handler symbol');
    assert.ok(symResp.result.some((s) => s.name === 'create_user_handler'), 'expected create_user_handler symbol');

    // Hover over `create_user_handler`
    const createLine = text.split('\n').findIndex((l) => l.includes('pub fn create_user_handler'));
    const hoverP = rpc.waitFor((m) => m.id === 3);
    rpc.send({
      jsonrpc: '2.0',
      id: 3,
      method: 'textDocument/hover',
      params: { textDocument: { uri }, position: { line: createLine, character: 10 } },
    });
    const hoverResp = await hoverP;
    assert.ok(hoverResp.result.contents.value.includes('@web.post("/users")'), 'hover should display @web.post("/users")');

    // Hover over `@web.get` attribute -> shows declared `pub attr get(path Text)` + doc
    const getAttrLine = text.split('\n').findIndex((l) => l.includes('@web.get("/health")'));
    const attrHoverP = rpc.waitFor((m) => m.id === 30);
    rpc.send({
      jsonrpc: '2.0',
      id: 30,
      method: 'textDocument/hover',
      params: { textDocument: { uri }, position: { line: getAttrLine, character: 2 } },
    });
    const attrHoverResp = await attrHoverP;
    assert.ok(attrHoverResp.result.contents.value.includes('pub attr get(path Text)'), `unexpected @web.get hover: ${attrHoverResp.result.contents.value}`);

    // Go to definition on `@web.get` MUST jump to `pub attr web.get(path Text)` in packages/taut-web/app.taut!
    const attrDefP = rpc.waitFor((m) => m.id === 31);
    rpc.send({
      jsonrpc: '2.0',
      id: 31,
      method: 'textDocument/definition',
      params: { textDocument: { uri }, position: { line: getAttrLine, character: 2 } },
    });
    const attrDefResp = await attrDefP;
    assert.ok(attrDefResp.result && attrDefResp.result.uri.endsWith('/packages/taut-web/app.taut'), `expected @web.get -> packages/taut-web/app.taut, got ${JSON.stringify(attrDefResp.result)}`);

    // Go to definition on `mount_annotated_routes!()` MUST jump to `pub comptime fn mount_annotated_routes` in packages/taut-web/app.taut!
    const mountLine = text.split('\n').findIndex((l) => l.trim().startsWith('mount_annotated_routes!()'));
    const mountDefP = rpc.waitFor((m) => m.id === 33);
    rpc.send({
      jsonrpc: '2.0',
      id: 33,
      method: 'textDocument/definition',
      params: { textDocument: { uri }, position: { line: mountLine, character: 4 } },
    });
    const mountDefResp = await mountDefP;
    assert.ok(mountDefResp.result && mountDefResp.result.uri.endsWith('/packages/taut-web/app.taut'), `expected mount_annotated_routes -> packages/taut-web/app.taut, got ${JSON.stringify(mountDefResp.result)}`);

    // Go to definition on `conn.get("/health")` MUST jump to HttpConn.get in std/net/http/http_client.taut!
    const connGetLine = text.split('\n').findIndex((l) => l.includes('conn.get("/health")'));
    const connGetCol = text.split('\n')[connGetLine].indexOf('conn.get') + 6;
    const connDefP = rpc.waitFor((m) => m.id === 32);
    rpc.send({
      jsonrpc: '2.0',
      id: 32,
      method: 'textDocument/definition',
      params: { textDocument: { uri }, position: { line: connGetLine, character: connGetCol } },
    });
    const connDefResp = await connDefP;
    assert.ok(connDefResp.result && connDefResp.result.uri.endsWith('/std/net/http/http_client.taut'), `expected std/net/http/http_client.taut, got ${JSON.stringify(connDefResp.result)}`);

    // Completion
    const compP = rpc.waitFor((m) => m.id === 4);
    rpc.send({
      jsonrpc: '2.0',
      id: 4,
      method: 'textDocument/completion',
      params: { textDocument: { uri }, position: { line: createLine, character: 0 } },
    });
    const compResp = await compP;
    assert.ok(compResp.result.some((c) => c.label === 'build_app'));

    // LSP 1.5: GPU `@gpu.kernel` + `@gpu.graph` CodeLens & Z3 Counterexample Quick Fix!
    const gpuUri = 'file:///tmp/vscode_smoke_gpu.taut';
    const gpuText = [
      'import taut_nn.gpu',
      '@gpu.kernel("elementwise")',
      'pub pure fn add_b(x List[Float32], b List[Float32], inout out List[Float32], n UInt32) {',
      '    let i = gpu_global_id_x() as Int',
      '    if i < (n as Int) { out[i] = x[i] + b[i] }',
      '}',
      '@gpu.kernel("elementwise")',
      'pub pure fn relu_k(x List[Float32], inout out List[Float32], n UInt32) {',
      '    let i = gpu_global_id_x() as Int',
      '    if i < (n as Int) { let v = x[i]; out[i] = if v > (0.0 as Float32) { v } else { 0.0 as Float32 } }',
      '}',
      '@gpu.graph',
      'pub pure fn fused_g(x List[Float32], b List[Float32], n UInt32) List[Float32] {',
      '    var t List[Float32] = list_filled(16, 0.0 as Float32)',
      '    var o List[Float32] = list_filled(16, 0.0 as Float32)',
      '    add_b(x, b, t, n)',
      '    relu_k(t, o, n)',
      '    o',
      '}',
    ].join('\n');
    const gpuDiagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === gpuUri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri: gpuUri, languageId: 'taut', version: 1, text: gpuText } },
    });
    await gpuDiagP;
    const lensP = rpc.waitFor((m) => m.id === 40);
    rpc.send({ jsonrpc: '2.0', id: 40, method: 'textDocument/codeLens', params: { textDocument: { uri: gpuUri } } });
    const lensResp = await lensP;
    assert.ok(
      lensResp.result.some((l) => l.command.title.includes('@gpu.graph') && l.command.title.includes('add_b__fused__relu_k')),
      `expected @gpu.graph fusion CodeLens, got: ${JSON.stringify(lensResp.result)}`
    );

    const badUri = 'file:///tmp/vscode_smoke_bad.taut';
    const badText = 'pub alias Pos = Int where self > 0\npub pure fn bad(x Int where self >= 0) Pos { x }\n';
    const badDiagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === badUri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri: badUri, languageId: 'taut', version: 1, text: badText } },
    });
    await badDiagP;
    const actP = rpc.waitFor((m) => m.id === 41);
    rpc.send({
      jsonrpc: '2.0',
      id: 41,
      method: 'textDocument/codeAction',
      params: {
        textDocument: { uri: badUri },
        range: { start: { line: 0, character: 0 }, end: { line: 2, character: 0 } },
        context: { diagnostics: [] },
      },
    });
    const actResp = await actP;
    assert.ok(
      actResp.result.some((a) => a.title.includes('counterexample unit test')),
      `expected Z3 counterexample unit test quickfix, got: ${JSON.stringify(actResp.result)}`
    );

    // Document Highlight + Folding Range + Inlay Hints on web_app/main.taut
    assert.equal(initResp.result.capabilities.documentHighlightProvider, true);
    assert.equal(initResp.result.capabilities.foldingRangeProvider, true);
    const foldP = rpc.waitFor((m) => m.id === 42);
    rpc.send({ jsonrpc: '2.0', id: 42, method: 'textDocument/foldingRange', params: { textDocument: { uri } } });
    const foldResp = await foldP;
    assert.ok(Array.isArray(foldResp.result) && foldResp.result.length > 0, 'expected folding ranges for web_app/main.taut');

    const hintP = rpc.waitFor((m) => m.id === 43);
    rpc.send({ jsonrpc: '2.0', id: 43, method: 'textDocument/inlayHint', params: { textDocument: { uri } } });
    const hintResp = await hintP;
    assert.ok(Array.isArray(hintResp.result) && hintResp.result.length > 0, 'expected inlay hints for web_app/main.taut');

    // Layer-3 Live Proof Goal Panel (`taut/proofGoals`) + Webview HTML renderer check
    const proofUri = 'file:///tmp/vscode_smoke_proof_goals.taut';
    const proofText = [
      'import std.proof',
      '',
      'pub proof fn add_zero_r(n Int)',
      '    ensures n + 0 == n',
      '{',
      '    proof {',
      '        intro n',
      '        induction n',
      '        refl',
      '        rewrite ih',
      '        refl',
      '    }',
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

    const midGoalP = rpc.waitFor((m) => m.id === 44);
    rpc.send({
      jsonrpc: '2.0',
      id: 44,
      method: 'taut/proofGoals',
      params: { textDocument: { uri: proofUri }, position: { line: 7, character: 12 } },
    });
    const midGoalResp = await midGoalP;
    assert.equal(midGoalResp.result.inProof, true, `expected inProof=true, got: ${JSON.stringify(midGoalResp.result)}`);
    assert.equal(midGoalResp.result.theorem, 'add_zero_r');
    assert.ok(Array.isArray(midGoalResp.result.goals) && midGoalResp.result.goals.length >= 1, 'expected open goals after `induction n`');

    const endGoalP = rpc.waitFor((m) => m.id === 45);
    rpc.send({
      jsonrpc: '2.0',
      id: 45,
      method: 'taut/proofGoals',
      params: { textDocument: { uri: proofUri }, position: { line: 10, character: 10 } },
    });
    const endGoalResp = await endGoalP;
    assert.equal(endGoalResp.result.inProof, true);
    assert.equal(endGoalResp.result.status, 'proved', `expected proved at end of proof block, got: ${JSON.stringify(endGoalResp.result)}`);
    assert.equal(endGoalResp.result.goals.length, 0);

    const { renderProofGoalsHtml, formatCounterexampleHint } = require('../client.js');
    const midHtml = renderProofGoalsHtml(midGoalResp.result);
    assert.ok(midHtml.includes('add_zero_r') && midHtml.includes('⊢'), 'mid-proof panel should show theorem and turnstile');
    const endHtml = renderProofGoalsHtml(endGoalResp.result);
    assert.ok(endHtml.includes('Q.E.D.'), 'completed proof panel should render Q.E.D. badge');

    // Inline counterexample decoration formatting (structured LSP data + fallback message)
    assert.equal(
      formatCounterexampleHint({ data: { counterexample: { x: '-1', total: '0' } } }),
      '⚡ counterexample: x = -1, total = 0'
    );
    assert.equal(
      formatCounterexampleHint({ message: 'V1004 violated\n= counterexample: qty = 500, avail = 10' }),
      '⚡ counterexample: qty = 500, avail = 10'
    );

    // Zero-dependency VSIX package builder verification
    const { execFileSync } = require('node:child_process');
    const os = require('node:os');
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
      assert.ok(
        buf.includes(Buffer.from('extension/taut_vscode_core.wasm')),
        'VSIX must contain formally verified Taut Wasm32 core (extension/taut_vscode_core.wasm)'
      );
    } finally {
      if (fs.existsSync(tmpVsix)) fs.unlinkSync(tmpVsix);
    }

    // Wave 2 LSP providers: typeDefinition, declaration, prepareRename, selectionRange, documentLink, taut/listTests
    assert.equal(initResp.result.capabilities.typeDefinitionProvider, true);
    assert.equal(initResp.result.capabilities.declarationProvider, true);
    assert.equal(initResp.result.capabilities.selectionRangeProvider, true);
    assert.equal(initResp.result.capabilities.renameProvider.prepareProvider, true);
    assert.ok(initResp.result.capabilities.documentLinkProvider);

    const ideUri = 'file:///tmp/vscode_smoke_ide_wave2.taut';
    const ideText = [
      'pub record Counter { count Int }',
      'pub pure fn bump(c Counter, delta Int) Int { c.count + delta }',
      'pub fn main() Int {',
      '    let c = Counter { count = 1 }',
      '    bump(c, 2)',
      '}',
      '@test fn test_one() { assert 1 == 1 }',
      '@test fn test_one_extra() { assert 2 == 2 }',
      '',
    ].join('\n');
    const ideDiagP = rpc.waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === ideUri);
    rpc.send({
      jsonrpc: '2.0',
      method: 'textDocument/didOpen',
      params: { textDocument: { uri: ideUri, languageId: 'taut', version: 1, text: ideText } },
    });
    await ideDiagP;

    const listP = rpc.waitFor((m) => m.id === 50);
    rpc.send({ jsonrpc: '2.0', id: 50, method: 'taut/listTests', params: { textDocument: { uri: ideUri } } });
    const listResp = await listP;
    assert.deepEqual(
      listResp.result.tests.map((t) => t.name),
      ['test_one', 'test_one_extra']
    );

    const clP = rpc.waitFor((m) => m.id === 51);
    rpc.send({ jsonrpc: '2.0', id: 51, method: 'textDocument/codeLens', params: { textDocument: { uri: ideUri } } });
    const clResp = await clP;
    assert.ok(clResp.result.some((l) => l.command.command === 'taut.runFile'));
    assert.ok(clResp.result.some((l) => l.command.command === 'taut.runAllTests'));
    assert.ok(clResp.result.some((l) => l.command.command === 'taut.runTest' && l.command.arguments[1] === 'test_one'));

    const tdP = rpc.waitFor((m) => m.id === 52);
    rpc.send({
      jsonrpc: '2.0',
      id: 52,
      method: 'textDocument/typeDefinition',
      params: { textDocument: { uri: ideUri }, position: { line: 4, character: 9 } },
    });
    const tdResp = await tdP;
    assert.equal(tdResp.result.range.start.line, 0, `expected Counter at line 0, got: ${JSON.stringify(tdResp.result)}`);

    const prP = rpc.waitFor((m) => m.id === 53);
    rpc.send({
      jsonrpc: '2.0',
      id: 53,
      method: 'textDocument/prepareRename',
      params: { textDocument: { uri: ideUri }, position: { line: 4, character: 5 } },
    });
    const prResp = await prP;
    assert.equal(prResp.result.placeholder, 'bump');

    const srP = rpc.waitFor((m) => m.id === 54);
    rpc.send({
      jsonrpc: '2.0',
      id: 54,
      method: 'textDocument/selectionRange',
      params: { textDocument: { uri: ideUri }, positions: [{ line: 4, character: 9 }] },
    });
    const srResp = await srP;
    assert.ok(Array.isArray(srResp.result) && srResp.result[0] && srResp.result[0].parent);

    // Verify `--exact` test filtering on the real `taut` CLI
    const tmpTestFile = path.join(os.tmpdir(), `taut-exact-filter-${process.pid}.taut`);
    try {
      fs.writeFileSync(tmpTestFile, '@test fn test_one() { assert true }\n@test fn test_one_extra() { assert false }\n');
      const exactOut = execFileSync(tautBin, ['test', tmpTestFile, '--filter', 'test_one', '--exact'], {
        encoding: 'utf8',
      });
      assert.ok(exactOut.includes('1 passed; 0 failed'), `expected --exact to run only test_one: ${exactOut}`);
    } finally {
      if (fs.existsSync(tmpTestFile)) fs.unlinkSync(tmpTestFile);
    }

    // Shutdown + exit
    const shutP = rpc.waitFor((m) => m.id === 5);
    rpc.send({ jsonrpc: '2.0', id: 5, method: 'shutdown', params: null });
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

test('formally verified Taut Wasm32 core powers VS Code extension helpers with liveObjects === 0', () => {
  const { execFileSync } = require('node:child_process');
  const wasmPath = path.join(EXT_DIR, 'taut_vscode_core.wasm');
  if (!fs.existsSync(wasmPath)) {
    execFileSync(findTautBin(), [
      'build',
      '--target',
      'wasm32',
      '--opt',
      'O2',
      '-o',
      wasmPath,
      path.join(REPO_ROOT, 'packages/taut-vscode/vscode_core.taut'),
    ]);
  }
  const client = require('../client.js');
  const before = client.getWasmCoreStatus();
  assert.equal(before.loaded, true, 'expected taut_vscode_core.wasm to load cleanly');
  assert.equal(before.liveObjects, 0);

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

  const after = client.getWasmCoreStatus();
  assert.equal(after.loaded, true);
  assert.equal(after.liveObjects, 0, 'expected 0 leaked Perceus objects in taut_vscode_core.wasm');
});
