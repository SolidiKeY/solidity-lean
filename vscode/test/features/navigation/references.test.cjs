// handler:DafnyReferencesHandler
// textDocument/references (and the same-file documentHighlight view of it) over recorded
// pinned-compiler output. No rendered-editor claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {shapes, token, tokenSettings} = require('./sources.cjs');

const order = list => [...list].sort((a, b) => (a.uri < b.uri ? -1 : a.uri > b.uri ? 1 : 0) || a.range.start.line - b.range.start.line || a.range.start.character - b.range.start.character);
const same = (actual, expected, message) => assert.deepEqual(order(actual), order(expected), message);
function open(t, files, name, options) {
  const w = workspace(files, options); t.after(() => w.dispose()); w.open(name);
  w.refs = (file, needle, nth, delta, includeDeclaration) => w.request('references', file, {position: w.at(file, needle, nth, delta), ...(includeDeclaration === undefined ? {} : {context: {includeDeclaration}})});
  w.place = (file, needle, nth, word) => ({uri: w.uri(file), range: w.span(file, needle, nth, word)});
  return w;
}

test('handler:DafnyReferencesHandler: all uses of a declaration are found from its name or from any use, with or without the declaration', async t => {
  const w = open(t, {'Shapes.sol': shapes}, 'Shapes.sol'), n = 'Shapes.sol';
  const declaration = w.place(n, 'public count', 0, 'count'), uses = [w.place(n, 'count = twice', 0, 'count'), w.place(n, 'count = v', 0, 'count')];
  same(await w.refs(n, 'public count', 0, 7), [declaration, ...uses]);
  same(await w.refs(n, 'count = v', 0, 0, true), [declaration, ...uses]);
  same(await w.refs(n, 'count = v', 0, 0, false), uses);
  // Types, enum members, struct members, events, errors, modifiers and free functions.
  same(await w.refs(n, 'struct Pair', 0, 7), [w.place(n, 'struct Pair', 0, 'Pair'), w.place(n, '=> Pair', 0, 'Pair'), w.place(n, 'Pair storage', 0, 'Pair')]);
  same(await w.refs(n, 'Mode.On', 0, 5), [w.place(n, 'Off, On', 0, 'On'), w.place(n, 'Mode.On', 0, 'On')]);
  same(await w.refs(n, 'p.left', 0, 2), [w.place(n, 'uint256 left', 0, 'left'), w.place(n, 'p.left', 0, 'left')]);
  same(await w.refs(n, 'event Changed', 0, 6, false), [w.place(n, 'emit Changed', 0, 'Changed')]);
  same(await w.refs(n, 'error Low', 0, 6, false), [w.place(n, 'revert Low', 0, 'Low')]);
  same(await w.refs(n, 'modifier positive', 0, 9, false), [w.place(n, 'positive(v) {', 0, 'positive')]);
  same(await w.refs(n, 'function twice', 0, 9, false), [w.place(n, 'twice(1)', 0, 'twice')]);
  // Same spelling, different declarations: parameter v of set, parameter v of positive, struct member left, function left.
  same(await w.refs(n, 'set(uint256 v', 0, 12), [w.place(n, 'set(uint256 v', 0, 'v'), w.place(n, 'positive(v) {', 0, 'v'), w.place(n, 'count = v', 0, 'v'), w.place(n, 'Changed(v)', 0, 'v')]);
  same(await w.refs(n, 'positive(uint256 v', 0, 17), [w.place(n, 'positive(uint256 v', 0, 'v'), w.place(n, 'v == 0', 0, 'v'), w.place(n, 'Low(v)', 0, 'v')]);
  same(await w.refs(n, 'function left', 0, 9), [w.place(n, 'function left', 0, 'left')]);
  // No declaration under the cursor: an empty list, never an error or a guess.
  assert.deepEqual(await w.refs(n, 'pragma'), []); assert.deepEqual(await w.refs(n, 'n * 2', 0, 4), []);
});
test('handler:DafnyReferencesHandler: document highlights are exactly the same-file references', async t => {
  const w = open(t, token, 'Main.sol', {settings: tokenSettings});
  const highlights = await w.request('documentHighlight', 'Main.sol', {position: w.at('Main.sol', 'supply < 10')});
  assert.deepEqual(highlights, [{range: w.span('Main.sol', 'supply < 10', 0, 'supply'), kind: 1}]);
  const references = await w.refs('Main.sol', 'supply < 10');
  assert.deepEqual(order(references.filter(r => r.uri === w.uri('Main.sol'))).map(r => r.range), highlights.map(h => h.range));
  assert.deepEqual(await w.request('documentHighlight', 'Main.sol', {position: {line: 0, character: 0}}), []);
});
test('handler:DafnyReferencesHandler: references cross files through imports, overrides stay separate and overloads are not merged', async t => {
  const w = open(t, token, 'Main.sol', {settings: tokenSettings});
  // Base.supply: declared and used in Base.sol, used in Main.sol.
  same(await w.refs('Main.sol', 'supply < 10'), [w.place('Base.sol', 'internal supply', 0, 'supply'), w.place('Base.sol', 'supply += by', 0, 'supply'), w.place('Main.sol', 'supply < 10', 0, 'supply')]);
  // The one-argument Main.bump: its declaration, the call from the overload, and (workspace-wide) Leaf's qualified call.
  assert.deepEqual(order(await w.refs('Main.sol', 'function bump(uint256 by)', 0, 9)),
    [w.place('Leaf.sol', 'Main.bump', 0, 'bump'), w.place('Main.sol', 'function bump(uint256 by)', 0, 'bump'), w.place('Main.sol', 'bump(a + b)', 0, 'bump')]);
  // The two-argument overload is never called; Base.bump is referenced only by super.
  assert.deepEqual(await w.refs('Main.sol', 'function bump(uint256 a', 0, 9, false), []);
  same(await w.refs('Main.sol', 'super.bump', 0, 6), [w.place('Base.sol', 'function bump', 0, 'bump'), w.place('Main.sol', 'super.bump', 0, 'bump')]);
  // A library function reached through an include path, and a remapped library contract.
  same(await w.refs('Main.sol', 'total.add', 0, 6), [w.place('Main.sol', 'total.add', 0, 'add'), w.place('lib/math/SafeMath.sol', 'function add', 0, 'add')]);
  same(await w.refs('Main.sol', 'Base, Ownable', 0, 6, false), [w.place('Main.sol', '{Ownable}', 0, 'Ownable'), w.place('Main.sol', 'Base, Ownable', 0, 'Ownable')]);
});
test('handler:DafnyReferencesHandler: dependents the document never imported are searched only inside a configured project root', async t => {
  const w = open(t, token, 'Base.sol', {settings: tokenSettings});
  const everywhere = await w.refs('Base.sol', 'internal supply', 0, 9);
  same(everywhere, [w.place('Base.sol', 'internal supply', 0, 'supply'), w.place('Base.sol', 'supply += by', 0, 'supply'), w.place('Main.sol', 'supply < 10', 0, 'supply')]);
  const local = open(t, token, 'Base.sol', {settings: tokenSettings, projectRoot: false});
  same(await local.refs('Base.sol', 'internal supply', 0, 9), [local.place('Base.sol', 'internal supply', 0, 'supply'), local.place('Base.sol', 'supply += by', 0, 'supply')]);
});
test('handler:DafnyReferencesHandler: unsaved buffers, edits during the search, stale versions and cancellation', async t => {
  const w = open(t, token, 'Base.sol', {settings: tokenSettings});
  w.open('Main.sol'); w.replace('Main.sol', token['Main.sol'].replace('require(supply < 10);', 'require(supply < 10);\n    supply = supply;'));
  const found = order(await w.refs('Base.sol', 'internal supply', 0, 9)).filter(r => r.uri === w.uri('Main.sol'));
  same(found, [w.place('Main.sol', 'supply < 10', 0, 'supply'), w.place('Main.sol', 'supply = s', 0, 'supply'), w.place('Main.sol', '= supply;', 0, 'supply')]);
  await assert.rejects(w.service.language('textDocument/references', {textDocument: {uri: w.uri('Base.sol'), version: 7}, position: {line: 0, character: 0}}), {code: -32801});
  const pending = w.refs('Base.sol', 'internal supply', 0, 9);
  w.replace('Base.sol', token['Base.sol'] + '// later\n');
  await assert.rejects(pending, {code: -32801});
  const cancelled = new AbortController(); cancelled.abort();
  await assert.rejects(w.request('references', 'Base.sol', {position: {line: 0, character: 0}}, cancelled.signal), {code: -32800});
});
