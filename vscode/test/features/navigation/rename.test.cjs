// handler:DafnyRenameHandler
// textDocument/prepareRename and textDocument/rename over recorded pinned-compiler output.
// Every accepted rename is recompiled by the (recorded) pinned compiler before it is returned.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {shapes, token, tokenSettings} = require('./sources.cjs');
const language = require('../../../src/language-services.cjs');

function open(t, files, name, options) {
  const w = workspace(files, options); t.after(() => w.dispose()); w.open(name);
  w.rename = (file, needle, nth, delta, newName) => w.request('rename', file, {position: w.at(file, needle, nth, delta), newName});
  w.prepare = (file, needle, nth, delta) => w.request('prepareRename', file, {position: w.at(file, needle, nth, delta)});
  return w;
}
// Apply one document's edits the way an editor does: all ranges refer to the original text.
function apply(text, edits) {
  return language.applyChanges(text, [...edits].sort((a, b) => language.offset(text, b.range.start) - language.offset(text, a.range.start)).map(e => ({range: e.range, text: e.newText})));
}
const byUri = edit => Object.fromEntries(edit.documentChanges.map(change => [change.textDocument.uri, change]));

test('handler:DafnyRenameHandler: prepareRename offers exactly the identifier under the cursor, or nothing', async t => {
  const w = open(t, {'Shapes.sol': shapes}, 'Shapes.sol'), n = 'Shapes.sol';
  assert.deepEqual(await w.prepare(n, 'count = v'), {range: w.span(n, 'count = v', 0, 'count'), placeholder: 'count'});
  assert.deepEqual(await w.prepare(n, 'public count', 0, 9), {range: w.span(n, 'public count', 0, 'count'), placeholder: 'count'});
  assert.deepEqual(await w.prepare(n, 'p.left', 0, 3), {range: w.span(n, 'p.left', 0, 'left'), placeholder: 'left'});
  for (const [needle, nth, delta] of [['pragma', 0, 0], ['uint256 public', 0, 2], ['n * 2', 0, 4], ['\u{1F600}', 0, 0], ['external pure', 0, 3]]) assert.equal(await w.prepare(n, needle, nth, delta), null, needle);
});
test('handler:DafnyRenameHandler: a rename edits every reference with exact UTF-16 ranges and the result compiles', async t => {
  const w = open(t, {'Shapes.sol': shapes}, 'Shapes.sol'), n = 'Shapes.sol';
  const edit = await w.rename(n, 'count = v', 0, 0, 'tally');
  assert.deepEqual(edit, {documentChanges: [{textDocument: {uri: w.uri(n), version: 1}, edits:
    [w.span(n, 'count = twice', 0, 'count'), w.span(n, 'count = v', 0, 'count'), w.span(n, 'public count', 0, 'count')].map(range => ({range, newText: 'tally'}))}]});
  const renamed = apply(shapes, edit.documentChanges[0].edits);
  assert.equal(renamed, shapes.replaceAll('count', 'tally')); assert.ok(renamed.includes('/* \u{1F600} */ uint256 public tally;\r\n'));
  // The request itself changed nothing; the edited text really is accepted by the compiler.
  assert.equal(w.doc(n).text, shapes); assert.equal(fs.readFileSync(w.file(n), 'utf8'), shapes);
  w.replace(n, renamed); assert.deepEqual(await w.prepare(n, 'tally = v'), {range: w.span(n, 'tally = v', 0, 'tally'), placeholder: 'tally'});
  // Only the selected declaration: struct member `left` is renamed, function `left` is not.
  const member = await w.rename(n, 'p.left', 0, 2, 'first');
  assert.deepEqual(member.documentChanges[0].edits.map(e => e.range), [w.span(n, 'p.left', 0, 'left'), w.span(n, 'uint256 left', 0, 'left')]);
  assert.ok(apply(renamed, member.documentChanges[0].edits).includes('function left(address a)'));
});
test('handler:DafnyRenameHandler: a workspace rename groups edits per file, versioning open buffers and leaving unopened files unversioned', async t => {
  const w = open(t, token, 'Base.sol', {settings: tokenSettings});
  const edit = await w.rename('Base.sol', 'internal supply', 0, 9, 'reserve'), changes = byUri(edit);
  assert.deepEqual(Object.keys(changes).sort(), [w.uri('Base.sol'), w.uri('Main.sol')].sort());
  assert.deepEqual(changes[w.uri('Base.sol')].textDocument, {uri: w.uri('Base.sol'), version: 1});
  assert.deepEqual(changes[w.uri('Main.sol')].textDocument, {uri: w.uri('Main.sol'), version: null});
  assert.equal(apply(token['Base.sol'], changes[w.uri('Base.sol')].edits), token['Base.sol'].replaceAll('supply', 'reserve'));
  assert.equal(apply(token['Main.sol'], changes[w.uri('Main.sol')].edits), token['Main.sol'].replaceAll('supply', 'reserve'));
  // An open dependent is edited at its buffer version and buffer positions, not its saved ones.
  w.open('Main.sol', undefined, 5); w.replace('Main.sol', '\n' + token['Main.sol']);
  const again = byUri(await w.rename('Base.sol', 'internal supply', 0, 9, 'reserve'));
  assert.deepEqual(again[w.uri('Main.sol')].textDocument, {uri: w.uri('Main.sol'), version: 6});
  assert.equal(apply('\n' + token['Main.sol'], again[w.uri('Main.sol')].edits), '\n' + token['Main.sol'].replaceAll('supply', 'reserve'));
  // Started from a use in the dependent, the same rename is produced.
  const fromUse = byUri(await w.rename('Main.sol', 'supply < 10', 0, 0, 'reserve'));
  assert.deepEqual(fromUse[w.uri('Base.sol')].edits.map(e => e.range).sort((a, b) => a.start.line - b.start.line), again[w.uri('Base.sol')].edits.map(e => e.range).sort((a, b) => a.start.line - b.start.line));
});
test('handler:DafnyRenameHandler: invalid names, collisions and specification text are refused before any edit is offered', async t => {
  const documented = shapes.replace('  function set(', '  /// @custom:key ensures count == v\r\n  function set(');
  const w = open(t, {'Shapes.sol': shapes, 'Spec.sol': documented}, 'Shapes.sol'), n = 'Shapes.sol';
  for (const name of ['', '1st', 'function', 'uint8', 'bytes32', 'a-b', 'a b', 'mapping', 'cé', 42, undefined])
    await assert.rejects(w.rename(n, 'count = v', 0, 0, name), {code: -32602, message: 'Invalid Solidity identifier'}, String(name));
  for (const name of ['pairs', 'Shapes', 'Mode', 'v', 'twice'])
    await assert.rejects(w.rename(n, 'count = v', 0, 0, name), {code: -32602, message: 'Rename would collide with an existing declaration'}, name);
  assert.equal(await w.rename(n, 'pragma', 0, 0, 'anything'), null);
  // A name mentioned by a specification comment needs a manual specification update.
  w.open('Spec.sol');
  await assert.rejects(w.rename('Spec.sol', 'count = v', 0, 0, 'tally'), {code: -32602, message: /specification text/});
  assert.equal((await w.rename('Spec.sol', 'p.left', 0, 0, 'q')).documentChanges[0].edits.length, 2);
  assert.equal(w.doc(n).text, shapes);
});
test('handler:DafnyRenameHandler: a rename the compiler rejects, a broken dependent, stale versions and cancellation never return edits', async t => {
  const w = open(t, token, 'Main.sol', {settings: tokenSettings});
  // Renaming only one link of an override chain would not compile: refused, not half applied.
  await assert.rejects(w.rename('Main.sol', 'function bump(uint256 by)', 0, 9, 'raise'), error => /override|Override/.test(error.message) && error.code !== -32801);
  await assert.rejects(w.service.language('textDocument/rename', {textDocument: {uri: w.uri('Main.sol'), version: 9}, position: {line: 0, character: 0}, newName: 'x'}), {code: -32801});
  const cancelled = new AbortController(); cancelled.abort();
  await assert.rejects(w.request('rename', 'Main.sol', {position: w.at('Main.sol', 'supply < 10'), newName: 'reserve'}, cancelled.signal), {code: -32800});
  // The document changes while the rename is validated: the stale edit is dropped.
  const pending = w.rename('Main.sol', 'supply < 10', 0, 0, 'reserve'); w.replace('Main.sol', token['Main.sol'] + '// later\n');
  await assert.rejects(pending, {code: -32801});
  // A dependent that does not compile could hide references: strict refusal.
  const broken = open(t, {...token, 'Leaf.sol': token['Leaf.sol'] + 'contract {\n'}, 'Base.sol', {settings: tokenSettings});
  await assert.rejects(broken.rename('Base.sol', 'internal supply', 0, 9, 'reserve'), {code: -32602, message: 'Fix dependent compiler errors before renaming'});
  // References still answer there; only the rewriting request is strict.
  assert.equal((await broken.request('references', 'Base.sol', {position: broken.at('Base.sol', 'internal supply', 0, 9)})).length, 3);
});
