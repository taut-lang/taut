'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');

let client = null;
let proofGoalsPanel = null;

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

async function activate(context) {
  const vscode = require('vscode');
  const outputChannel = vscode.window.createOutputChannel('Taut Language Server');
  context.subscriptions.push(outputChannel);

  const watcher = await startClient(vscode, outputChannel);
  context.subscriptions.push(watcher);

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

  const debugCmd = vscode.commands.registerCommand('taut.debugFile', async () => {
    const editor = vscode.window.activeTextEditor;
    if (!editor || editor.document.languageId !== 'taut') {
      vscode.window.showWarningMessage('Open a .taut file to build & debug with Taut.');
      return;
    }
    await editor.document.save();
    const filePath = editor.document.uri.fsPath;
    const cmd = resolveTautExecutable(vscode);
    const outBin = path.join(os.tmpdir(), `taut_dbg_${path.basename(filePath, '.taut')}`);
    const { execFile } = require('child_process');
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

  const runTestCmd = vscode.commands.registerCommand('taut.runTest', async (filePathArg) => {
    const editor = vscode.window.activeTextEditor;
    const filePath = filePathArg || (editor && editor.document.uri.fsPath);
    if (!filePath) {
      vscode.window.showWarningMessage('Open a .taut test file to run Taut tests.');
      return;
    }
    const cmd = resolveTautExecutable(vscode);
    const term = vscode.window.createTerminal('Taut Test');
    term.show(true);
    term.sendText(`${cmd} test "${filePath}"`);
  });
  context.subscriptions.push(runTestCmd);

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
  resolveTautExecutable,
  renderProofGoalsHtml,
  formatCounterexampleHint,
};
