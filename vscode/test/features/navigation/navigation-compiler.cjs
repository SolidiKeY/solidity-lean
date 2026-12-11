// Explicit pinned-compiler control for the navigation suites; no kernel/UI claim.
// Run with SOLKEY_ROOT (missing compiler prerequisites fail, never skip):
//   node vscode/test/features/navigation/navigation-compiler.cjs            check every recording
//   node vscode/test/features/navigation/navigation-compiler.cjs --record   rewrite compiler-asts.json
// Every compilation the suites request is performed by the real pinned compiler and
// compared with (or recorded to) compiler-asts.json; unused recordings are refused.
'use strict';
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {after} = require('node:test');
const assert = require('node:assert/strict');
const {pathToFileURL} = require('node:url');
const record = process.argv.includes('--record');
(async () => {
  const {compileFixture} = await import(pathToFileURL(path.resolve(__dirname, '../../../../scripts/solc-ast.mjs')).href);
  const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'navigation-compiler-'));
  globalThis.navigationCompiler = {record, compile(project, text, trim) {
    const source = project.files[project.mainSource].path;
    try {
      const compiled = compileFixture({args: ['--source', source, '--out', path.join(scratch, 'out.json'), '--no-wrapper'], sourceBytes: Buffer.from(text, 'utf8'), project, analysisOnly: true, quiet: true});
      return {asts: trim(compiled.rawAsts), diagnostics: compiled.diagnostics.map(d => ({severity: d.severity, errorCode: d.errorCode, message: d.message, sourceLocation: d.sourceLocation}))};
    } catch (error) {
      if (!Array.isArray(error.diagnostics)) throw error;
      return {error: error.message, diagnostics: error.diagnostics.map(d => ({severity: d.severity, errorCode: d.errorCode, message: d.message, sourceLocation: d.sourceLocation}))};
    }
  }};
  const fixture = require('./fixture.cjs');
  for (const file of fs.readdirSync(__dirname).filter(name => name.endsWith('.test.cjs')).sort()) require(path.join(__dirname, file));
  after(() => {
    fs.rmSync(scratch, {recursive: true, force: true});
    const kept = Object.fromEntries(Object.keys(fixture.store).filter(key => fixture.used.has(key)).sort().map(key => [key, fixture.store[key]]));
    if (record) fs.writeFileSync(fixture.RECORDED, JSON.stringify(kept) + '\n');
    else assert.deepEqual(Object.keys(fixture.store).sort(), Object.keys(kept), 'compiler-asts.json holds recordings no suite requests');
  });
})().catch(error => { console.error(error); process.exitCode = 1; });
