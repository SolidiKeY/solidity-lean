// handler:DafnyDocumentSymbolHandler
// textDocument/documentSymbol over recorded pinned-compiler output. No rendered-outline claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {workspace, slice} = require('./fixture.cjs').suite(__filename);
const {shapes, token, tokenSettings} = require('./sources.cjs');
const language = require('../../../src/language-services.cjs');

const outline = (text, symbols) => symbols.map(s => [s.name, s.kind, slice(text, s.selectionRange), ...(s.children.length ? [outline(text, s.children)] : [])]);
const inside = (text, outer, inner) => language.offset(text, outer.start) <= language.offset(text, inner.start) && language.offset(text, inner.end) <= language.offset(text, outer.end);
function wellFormed(text, symbols, parent) {
  for (const s of symbols) {
    assert.ok(inside(text, s.range, s.selectionRange), s.name + ': selection outside its range');
    if (parent) assert.ok(inside(text, parent.range, s.range), s.name + ': child outside its parent');
    assert.equal(typeof s.detail, 'string'); wellFormed(text, s.children, s);
  }
}

test('handler:DafnyDocumentSymbolHandler: the outline is the compiler declaration tree with exact UTF-16 CRLF ranges', async t => {
  const w = workspace({'Shapes.sol': shapes}); t.after(() => w.dispose()); w.open('Shapes.sol');
  const symbols = await w.request('documentSymbol', 'Shapes.sol');
  assert.deepEqual(outline(shapes, symbols), [
    ['Price', 26, 'Price'], ['Low', 5, 'Low'], ['twice', 12, 'twice'],
    ['Pair', 23, 'Pair', [['left', 13, 'left'], ['right', 13, 'right']]],
    ['Mode', 10, 'Mode', [['Off', 22, 'Off'], ['On', 22, 'On']]],
    ['Shapes', 5, 'Shapes', [['count', 13, 'count'], ['pairs', 13, 'pairs'], ['Changed', 24, 'Changed'], ['positive', 6, 'positive'],
      ['constructor', 12, 'constructor() { count = twice(1); }'], ['receive', 12, 'receive() external payable {}'], ['fallback', 12, 'fallback() external {}'],
      ['set', 12, 'set'], ['mode', 12, 'mode'], ['left', 12, 'left']]]
  ]);
  wellFormed(shapes, symbols);
  // The astral comment counts two UTF-16 units and CRLF never shifts a column.
  const contract = symbols.at(-1), count = contract.children[0];
  assert.deepEqual(count.selectionRange, w.range(9, 26, 9, 31)); assert.deepEqual(count.range, w.range(9, 11, 9, 31));
  assert.deepEqual(contract.range, {start: {line: 8, character: 0}, end: {line: 19, character: 1}});
  assert.equal(count.detail, 'uint256'); assert.equal(contract.children[1].detail, 'mapping(address => struct Pair)');
  assert.equal(w.state.compilations, 1);
  // A second request reuses the compilation and returns equal, independent data.
  const again = await w.request('documentSymbol', 'Shapes.sol'); assert.deepEqual(again, symbols); assert.equal(w.state.compilations, 1);
});
test('handler:DafnyDocumentSymbolHandler: only the requested document is outlined, never its imports or libraries', async t => {
  const w = workspace(token, {settings: tokenSettings}); t.after(() => w.dispose()); w.open('Main.sol');
  const symbols = await w.request('documentSymbol', 'Main.sol');
  assert.deepEqual(outline(token['Main.sol'], symbols), [['Main', 5, 'Main', [['total', 13, 'total'], ['guarded', 6, 'guarded'], ['bump', 12, 'bump'], ['bump', 12, 'bump']]]]);
  // Overloads stay distinct symbols at their own names.
  const [first, second] = symbols[0].children.slice(2);
  assert.deepEqual(first.selectionRange, w.span('Main.sol', 'function bump(uint256 by)', 0, 'bump')); assert.deepEqual(second.selectionRange, w.span('Main.sol', 'function bump(uint256 a', 0, 'bump'));
  w.open('lib/math/SafeMath.sol');
  assert.deepEqual(outline(token['lib/math/SafeMath.sol'], await w.request('documentSymbol', 'lib/math/SafeMath.sol')), [['SafeMath', 5, 'SafeMath', [['add', 12, 'add']]]]);
});
test('handler:DafnyDocumentSymbolHandler: edits re-outline the new text; stale versions, closed and unknown documents are refused', async t => {
  const w = workspace({'Shapes.sol': shapes}); t.after(() => w.dispose()); w.open('Shapes.sol');
  await w.request('documentSymbol', 'Shapes.sol');
  const at = w.at('Shapes.sol', 'enum Mode');
  w.change('Shapes.sol', [{range: {start: at, end: at}, text: 'enum Extra { A }\r\n'}]);
  const symbols = await w.request('documentSymbol', 'Shapes.sol'), text = w.doc('Shapes.sol').text;
  assert.deepEqual(outline(text, symbols).map(s => s[0]), ['Price', 'Low', 'twice', 'Pair', 'Extra', 'Mode', 'Shapes']);
  wellFormed(text, symbols); assert.ok(symbols.every(s => !s.detail.startsWith('Outdated')));
  assert.equal(symbols.at(-1).range.start.line, 9);
  await assert.rejects(w.service.language('textDocument/documentSymbol', {textDocument: {uri: w.uri('Shapes.sol'), version: 1}}), {code: -32801});
  await assert.rejects(w.service.language('textDocument/documentSymbol', {textDocument: {uri: w.uri('Missing.sol'), version: 1}}), {code: -32801});
  const controller = new AbortController(); controller.abort();
  await assert.rejects(w.request('documentSymbol', 'Shapes.sol', {}, controller.signal), {code: -32800});
  w.close('Shapes.sol');
  await assert.rejects(w.service.language('textDocument/documentSymbol', {textDocument: {uri: w.uri('Shapes.sol'), version: 2}}), {code: -32801});
});
test('handler:DafnyDocumentSymbolHandler: a document that never compiled has no outline, and a broken edit keeps a marked relocated one', async t => {
  const w = workspace({'Shapes.sol': shapes, 'Bad.sol': 'contract Bad {'}); t.after(() => w.dispose());
  w.open('Bad.sol'); assert.deepEqual(await w.request('documentSymbol', 'Bad.sol'), []);
  w.open('Shapes.sol'); const fresh = await w.request('documentSymbol', 'Shapes.sol');
  const at = w.at('Shapes.sol', 'enum Mode');
  w.change('Shapes.sol', [{range: {start: at, end: at}, text: 'enum {\r\n'}]);
  const old = await w.request('documentSymbol', 'Shapes.sol'), text = w.doc('Shapes.sol').text;
  assert.equal(w.doc('Shapes.sol').index, null);
  // Declarations away from the edit keep their names at exact new positions.
  assert.deepEqual(outline(text, old).map(s => s[0]), ['Price', 'Low', 'twice', 'Pair', 'Mode', 'Shapes']);
  wellFormed(text, old);
  const flat = list => list.flatMap(s => [s, ...flat(s.children)]);
  assert.ok(flat(old).every(s => s.detail.startsWith('Outdated: '))); assert.ok(flat(fresh).every(s => !s.detail.startsWith('Outdated')));
  assert.equal(old.at(-1).range.start.line, fresh.at(-1).range.start.line + 1);
});
