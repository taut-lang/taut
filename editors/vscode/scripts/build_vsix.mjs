#!/usr/bin/env node
'use strict';

/**
 * Zero-dependency VS Code `.vsix` packager for `editors/vscode/`.
 * Emits a valid OPC/ZIP archive containing `[Content_Types].xml`,
 * `extension.vsixmanifest`, and `extension/...` files.
 *
 * Usage:
 *   node scripts/build_vsix.mjs [--out path/to/taut-language.vsix]
 */

import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const EXT_DIR = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(EXT_DIR, '..', '..');

function ensureWasmCoreBuilt() {
  const wasmPath = path.join(EXT_DIR, 'taut_vscode_core.wasm');
  if (fs.existsSync(wasmPath)) return;
  const srcPath = path.join(REPO_ROOT, 'packages', 'taut-vscode', 'vscode_core.taut');
  if (!fs.existsSync(srcPath)) return;
  const exe = process.platform === 'win32' ? '.exe' : '';
  const candidates = [
    process.env.TAUT_BIN,
    path.join(REPO_ROOT, 'target', 'release', `taut${exe}`),
    path.join(REPO_ROOT, 'target', 'debug', `taut${exe}`),
  ].filter((p) => p && fs.existsSync(p));
  const tautBin = candidates[0] || `taut${exe}`;
  execFileSync(tautBin, ['build', '--allow-partial-coverage', '--target', 'wasm32', '--opt', 'O2', '-o', wasmPath, srcPath], {
    stdio: 'inherit',
  });
}

function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) {
    c ^= buf[i];
    for (let k = 0; k < 8; k++) {
      c = (c >>> 1) ^ (0xedb88320 & -(c & 1));
    }
  }
  return (c ^ 0xffffffff) >>> 0;
}

function buildZip(entries) {
  const localParts = [];
  const centralParts = [];
  let offset = 0;

  for (const { name, data } of entries) {
    const nameBuf = Buffer.from(name, 'utf8');
    const rawBuf = Buffer.isBuffer(data) ? data : Buffer.from(data, 'utf8');
    const compBuf = zlib.deflateRawSync(rawBuf, { level: 6 });
    const crc = crc32(rawBuf);

    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0); // local file header sig
    local.writeUInt16LE(20, 4); // version needed
    local.writeUInt16LE(0, 6); // flags
    local.writeUInt16LE(8, 8); // compression = deflate
    local.writeUInt16LE(0, 10); // mod time
    local.writeUInt16LE(0x5821, 12); // mod date
    local.writeUInt32LE(crc, 14);
    local.writeUInt32LE(compBuf.length, 18);
    local.writeUInt32LE(rawBuf.length, 22);
    local.writeUInt16LE(nameBuf.length, 26);
    local.writeUInt16LE(0, 28); // extra len
    localParts.push(local, nameBuf, compBuf);

    const central = Buffer.alloc(46);
    central.writeUInt32LE(0x02014b50, 0); // central dir header sig
    central.writeUInt16LE(20, 4); // version made by
    central.writeUInt16LE(20, 6); // version needed
    central.writeUInt16LE(0, 8); // flags
    central.writeUInt16LE(8, 10); // deflate
    central.writeUInt16LE(0, 12);
    central.writeUInt16LE(0x5821, 14);
    central.writeUInt32LE(crc, 16);
    central.writeUInt32LE(compBuf.length, 20);
    central.writeUInt32LE(rawBuf.length, 24);
    central.writeUInt16LE(nameBuf.length, 28);
    central.writeUInt16LE(0, 30);
    central.writeUInt16LE(0, 32);
    central.writeUInt16LE(0, 34);
    central.writeUInt16LE(0, 36);
    central.writeUInt32LE(0, 38);
    central.writeUInt32LE(offset, 42);
    centralParts.push(central, nameBuf);

    offset += local.length + nameBuf.length + compBuf.length;
  }

  const centralBuf = Buffer.concat(centralParts);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(0, 4);
  eocd.writeUInt16LE(0, 6);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(centralBuf.length, 12);
  eocd.writeUInt32LE(offset, 16);
  eocd.writeUInt16LE(0, 20);

  return Buffer.concat([...localParts, centralBuf, eocd]);
}

function escapeXml(s) {
  return String(s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function main() {
  ensureWasmCoreBuilt();
  const pkg = JSON.parse(fs.readFileSync(path.join(EXT_DIR, 'package.json'), 'utf8'));
  let outPath = path.join(EXT_DIR, `${pkg.name}-${pkg.version}.vsix`);
  const outIdx = process.argv.indexOf('--out');
  if (outIdx !== -1 && process.argv[outIdx + 1]) {
    outPath = path.resolve(process.argv[outIdx + 1]);
  }

  const contentTypes = `<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">
  <Default Extension=".json" ContentType="application/json"/>
  <Default Extension=".js" ContentType="application/javascript"/>
  <Default Extension=".cjs" ContentType="application/javascript"/>
  <Default Extension=".mjs" ContentType="application/javascript"/>
  <Default Extension=".md" ContentType="text/markdown"/>
  <Default Extension=".txt" ContentType="text/plain"/>
  <Default Extension=".wasm" ContentType="application/wasm"/>
  <Default Extension=".vsixmanifest" ContentType="text/xml"/>
</Types>
`;

  const manifest = `<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011">
  <Metadata>
    <Identity Language="en-US" Id="${escapeXml(pkg.name)}" Version="${escapeXml(pkg.version)}" Publisher="${escapeXml(pkg.publisher || 'taut-lang')}" />
    <DisplayName>${escapeXml(pkg.displayName || pkg.name)}</DisplayName>
    <Description xml:space="preserve">${escapeXml(pkg.description || '')}</Description>
    <License>extension/LICENSE</License>
  </Metadata>
  <Installation>
    <InstallationTarget Id="Microsoft.VisualStudio.Code" />
  </Installation>
  <Dependencies />
  <Assets>
    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true" />
    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true" />
    <Asset Type="Microsoft.VisualStudio.Services.Content.License" Path="extension/LICENSE" Addressable="true" />
  </Assets>
</PackageManifest>
`;

  const relFiles = [
    'package.json',
    'client.js',
    'taut_vscode_core.wasm',
    'language-configuration.json',
    'LICENSE',
    'README.md',
    'syntaxes/taut.tmLanguage.json',
  ];

  const entries = [
    { name: '[Content_Types].xml', data: contentTypes },
    { name: 'extension.vsixmanifest', data: manifest },
  ];

  for (const rel of relFiles) {
    const abs = path.join(EXT_DIR, rel);
    if (!fs.existsSync(abs)) {
      throw new Error(`Missing required extension file: ${rel}`);
    }
    entries.push({
      name: `extension/${rel}`,
      data: fs.readFileSync(abs),
    });
  }

  // Bundle production `node_modules` runtime files when present so the `.vsix`
  // is 100% self-contained and immediately installable in VS Code.
  const nmRoot = path.join(EXT_DIR, 'node_modules');
  if (fs.existsSync(nmRoot)) {
    const allowedExts = new Set(['.js', '.cjs', '.mjs', '.json', '.md', '.txt']);
    const walkNodeModules = (dir) => {
      for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
        const full = path.join(dir, ent.name);
        if (ent.isDirectory()) {
          if (
            ent.name === '.bin' ||
            ent.name === '.github' ||
            ent.name === 'test' ||
            ent.name === 'tests' ||
            ent.name === 'docs'
          ) {
            continue;
          }
          walkNodeModules(full);
        } else if (ent.isFile()) {
          if (
            ent.name === '.package-lock.json' ||
            ent.name.endsWith('.d.ts') ||
            ent.name.endsWith('.map') ||
            ent.name === '.DS_Store'
          ) {
            continue;
          }
          const ext = path.extname(ent.name).toLowerCase();
          if (!allowedExts.has(ext)) {
            continue;
          }
          const relPosix = path.relative(EXT_DIR, full).split(path.sep).join('/');
          entries.push({
            name: `extension/${relPosix}`,
            data: fs.readFileSync(full),
          });
        }
      }
    };
    walkNodeModules(nmRoot);
  }

  const zipBuf = buildZip(entries);
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, zipBuf);
  console.log(`Built VSIX package -> ${outPath} (${zipBuf.length} bytes, ${entries.length} entries)`);
}

main();
