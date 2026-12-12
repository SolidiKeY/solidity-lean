// handler:DafnyWorkspaceSymbolHandler
// workspace/symbol over recorded pinned-compiler output. No rendered quick-open claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {token, tokenSettings, header} = require('./sources.cjs');

function open(t, files, options) { const w = workspace(files, {settings: tokenSettings, ...options}); t.after(() => w.dispose()); return w; }
const rows = (w, symbols) => symbols.map(s => [s.name, s.kind, path.relative(w.root, new URL(s.location.uri).pathname).split(path.sep).join('/'), s.location.range.start.line, s.location.range.start.character]).sort((a, b) => a.join().localeCompare(b.join()));

test('handler:DafnyWorkspaceSymbolHandler: a query finds matching declarations in unopened files, case-insensitively, once each', async t => {
  const w = open(t, token);
  const found = await w.service.workspaceSymbols('bump');
  assert.deepEqual(rows(w, found), [['bump', 12, 'Base.sol', 6, 11], ['bump', 12, 'Leaf.sol', 3, 33], ['bump', 12, 'Main.sol', 10, 11], ['bump', 12, 'Main.sol', 9, 11]]);
  for (const symbol of found) assert.deepEqual(symbol.location.range.end, {line: symbol.location.range.start.line, character: symbol.location.range.start.character + 4});
  assert.deepEqual(rows(w, await w.service.workspaceSymbols('BUMP')), rows(w, found));
  // Substring match on the declaration name; the same declaration seen from several roots is reported once.
  assert.deepEqual(rows(w, await w.service.workspaceSymbols('wnabl')), [['Ownable', 5, 'vendor/oz/Ownable.sol', 2, 18]]);
  assert.deepEqual(rows(w, await w.service.workspaceSymbols('SafeMath')), [['SafeMath', 5, 'lib/math/SafeMath.sol', 2, 8]]);
  assert.deepEqual(await w.service.workspaceSymbols('NoSuchDeclaration'), []);
  // Nothing was opened or published by searching.
  assert.equal(w.service.docs.size, 0); assert.deepEqual(w.events.filter(e => e.method === 'textDocument/publishDiagnostics'), []);
});
test('handler:DafnyWorkspaceSymbolHandler: files that cannot mention the query are not compiled, and excluded directories are not searched', async t => {
  const w = open(t, {...token, 'node_modules/dep/Dep.sol': header + 'contract Ownable {}\n', 'out/Old.sol': header + 'contract Ownable {}\n', '.git/Hidden.sol': header + 'contract Ownable {}\n', 'notes/Ownable.txt': 'Ownable'});
  assert.deepEqual(rows(w, await w.service.workspaceSymbols('Ownable')), [['Ownable', 5, 'vendor/oz/Ownable.sol', 2, 18]]);
  // Only sources whose own text mentions the query are compiled as roots.
  const mentioning = Object.entries(token).filter(([, text]) => text.toLowerCase().includes('ownable')).length;
  assert.equal(w.state.compilations, mentioning);
});
test('handler:DafnyWorkspaceSymbolHandler: unsaved buffers replace their saved files', async t => {
  const w = open(t, {...token, 'Extra.sol': header + 'contract OnDiskOnly {}\n'});
  const where = symbols => rows(w, symbols).map(([name, , file, line, character]) => [name, file, line, character]);
  w.open('Base.sol'); w.replace('Base.sol', token['Base.sol'].replace('uint256 internal supply;', 'uint256 internal supply;\n  uint256 internal freshlyTyped;'));
  assert.deepEqual(where(await w.service.workspaceSymbols('freshlyTyped')), [['freshlyTyped', 'Base.sol', 5, 19]]);
  assert.equal(fs.readFileSync(w.file('Base.sol'), 'utf8'), token['Base.sol']);
  // A name that exists only on disk is gone while a buffer without it is open, and back after close.
  assert.deepEqual(where(await w.service.workspaceSymbols('OnDiskOnly')), [['OnDiskOnly', 'Extra.sol', 2, 9]]);
  w.open('Extra.sol'); w.replace('Extra.sol', header + '\ncontract InBufferOnly {}\n');
  assert.deepEqual(await w.service.workspaceSymbols('OnDiskOnly'), []);
  assert.deepEqual(where(await w.service.workspaceSymbols('InBufferOnly')), [['InBufferOnly', 'Extra.sol', 3, 9]]);
  w.close('Extra.sol');
  assert.deepEqual(where(await w.service.workspaceSymbols('OnDiskOnly')), [['OnDiskOnly', 'Extra.sol', 2, 9]]);
  assert.deepEqual(await w.service.workspaceSymbols('InBufferOnly'), []);
});
test('handler:DafnyWorkspaceSymbolHandler: a file that does not compile is reported in the log and does not hide the others', async t => {
  const w = open(t, {...token, 'Broken.sol': header + 'contract Broken { function bump( }\n'});
  const found = await w.service.workspaceSymbols('bump');
  assert.equal(found.length, 4); assert.ok(found.every(s => !s.location.uri.endsWith('Broken.sol')));
  const logs = w.events.filter(e => e.method === 'window/logMessage').map(e => e.params.message);
  assert.equal(logs.length, 1); assert.match(logs[0], /^Workspace index: .*Broken\.sol: /);
});
test('handler:DafnyWorkspaceSymbolHandler: cancellation, concurrent edits and a disposed service refuse instead of answering partially', async t => {
  const w = open(t, token);
  const cancelled = new AbortController(); cancelled.abort();
  await assert.rejects(w.service.workspaceSymbols('bump', cancelled.signal), {code: -32800});
  const later = new AbortController(), run = w.service.analysisPool.run; let calls = 0;
  w.service.analysisPool.run = async (...args) => { if (++calls === 2) later.abort(); return run(...args); };
  await assert.rejects(w.service.workspaceSymbols('bump', later.signal), {code: -32800});
  w.service.analysisPool.run = run;
  // A buffer edited while the workspace is indexed invalidates the whole answer.
  w.open('Base.sol'); const pending = w.service.workspaceSymbols('bump'); w.replace('Base.sol', token['Base.sol'] + '// later\n');
  await assert.rejects(pending, {code: -32801});
  assert.equal((await w.service.workspaceSymbols('bump')).length, 4);
  const closed = open(t, token); await closed.service.dispose();
  await assert.rejects(closed.service.workspaceSymbols('bump'), {code: -32800});
});
