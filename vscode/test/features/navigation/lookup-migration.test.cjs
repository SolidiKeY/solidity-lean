// behavior:symbol-lookup-and-diagnostic-migration and its sixteen lookup scenarios.
// Historical ("Outdated") lookups are captured from recorded pinned-compiler output and
// migrated across edits that the recorded compiler rejects. Where a test claims an old
// binding had to be retired, the recorded compiler's answer for the edited text shows why.
// Read-only lookups only: no verification, proof or rendered-editor claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {store, scopes} = require('./sources.cjs');
const lookup = require('../../../src/lookup-state.cjs');
const solidityText = require('../../../src/solidity-text.cjs');

const N = 'Store.sol';
function open(t) {
  const w = workspace(store); t.after(() => w.dispose()); w.open(N);
  w.ins = (needle, nth, delta, text) => { const at = w.at(N, needle, nth, delta); return {range: {start: at, end: at}, text}; };
  // Replace the last `word` inside the nth needle; either may span lines.
  w.put = (needle, nth, word, text) => ({range: {start: w.at(N, needle, nth, needle.lastIndexOf(word)), end: w.at(N, needle, nth, needle.lastIndexOf(word) + word.length)}, text});
  w.del = (needle, nth, word) => w.put(needle, nth, word, '');
  // A change that only breaks compilation, after the last token of the file.
  w.broken = () => { const lines = w.doc(N).text.split('\r\n'); const at = {line: lines.length - 1, character: 0}; return {range: {start: at, end: at}, text: 'BROKEN\r\n'}; };
  w.define = (needle, nth, delta) => w.request('definition', N, {position: w.at(N, needle, nth, delta)});
  w.place = (needle, nth, word) => ({uri: w.uri(N), range: w.span(N, needle, nth, word)});
  // Positions are given against the text before the edit, lowest in the file first.
  w.edit = async (...changes) => { await w.request('documentSymbol', N); assert.ok(w.doc(N).lookup && !w.doc(N).lookup.outdated); w.change(N, [w.broken(), ...changes.reverse()]); };
  w.historical = () => { assert.equal(w.doc(N).index, null); assert.equal(w.doc(N).compiled, null); return w.doc(N).lookup; };
  return w;
}
const X = ['public x', 0, 'x'];
const sortRanges = list => [...list].sort((a, b) => a.uri.localeCompare(b.uri) || a.range.start.line - b.range.start.line || a.range.start.character - b.range.start.character);

test('scenario:lookup-migration-incomplete-edit: lookups away from an incomplete insertion keep exact relocated ranges', async t => {
  const w = open(t);
  await w.request('documentSymbol', N);
  w.change(N, [w.ins('  function second', 0, 0, '  function incomplete( {\r\n')]);
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X));
  assert.ok(w.historical().outdated);
  const hover = await w.request('hover', N, {position: w.at(N, 'return x + limit', 0, 7)});
  assert.deepEqual(hover, {contents: {kind: 'plaintext', value: 'Outdated: x: uint256'}, range: w.span(N, 'return x + limit', 0, 'x')});
  assert.deepEqual(sortRanges(await w.request('references', N, {position: w.at(N, 'return x + limit', 0, 7)})),
    [w.place(...X), w.place('return x + limit', 0, 'x'), w.place('if (x > 0)', 0, 'x'), w.place('pick(x)', 0, 'x'), w.place('x = v;', 0, 'x'), w.place('x = v + 1', 0, 'x')]);
  const symbols = await w.request('documentSymbol', N), members = symbols[0].children;
  assert.deepEqual(members.map(s => s.name), ['Slot', 'x', 'slot', 'get', 'pick', 'pick', 'use', 'set', 'second']);
  assert.deepEqual(members.at(-1).selectionRange, w.span(N, 'function second', 0, 'second')); assert.equal(members.at(-1).selectionRange.start.line, 20);
  assert.ok(members.every(s => s.detail.startsWith('Outdated: ')));
  // Completing the edit returns to current compiler answers without the marker.
  w.change(N, [w.put('  function incomplete( {\r\n', 0, '  function incomplete( {\r\n', '')]);
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); assert.ok(w.doc(N).index); assert.equal(w.doc(N).lookup.outdated, false);
});
test('scenario:lookup-migration-foreign-dependency: a dependency target survives a local edit and is dropped when the dependency or the imports change', async t => {
  const limit = w => ({uri: w.uri('Dep.sol'), range: w.span('Dep.sol', 'internal limit', 0, 'limit')});
  const a = open(t); await a.edit();
  assert.deepEqual(await a.define('return x + limit', 0, 11), limit(a)); a.historical();
  assert.deepEqual(sortRanges(await a.request('references', N, {position: a.at(N, 'return x + limit', 0, 11)})), sortRanges([limit(a), a.place('return x + limit', 0, 'limit')]));
  // The dependency is opened with different text: nothing historical may point into it.
  a.open('Dep.sol', store['Dep.sol'].replace('uint256 internal limit', 'uint8 internal limit'));
  assert.equal(await a.define('return x + limit', 0, 11), null); assert.equal(await a.define('return x + limit', 0, 7), null); assert.equal(a.doc(N).lookup, null);
  // The dependency changes on disk with no notification.
  const b = open(t); await b.edit(); assert.deepEqual(await b.define('return x + limit', 0, 11), limit(b));
  fs.writeFileSync(b.file('Dep.sol'), store['Dep.sol'] + '// changed on disk\n');
  assert.equal(await b.define('return x + limit', 0, 11), null); assert.equal(await b.define('return x + limit', 0, 7), null);
  // An import directive is added: every prior binding is void, local ones included.
  const c = open(t); await c.edit(c.ins('// \u{1F600} astral', 0, 0, 'import "./Other.sol";\r\n'));
  assert.equal(c.doc(N).lookup, null); assert.equal(await c.define('return x + limit', 0, 7), null); assert.deepEqual(await c.request('documentSymbol', N), []);
});
test('scenario:lookup-utf16-multichange: several sequential changes in one notification relocate by UTF-16 units across CRLF and astral text', async t => {
  const w = open(t);
  await w.request('documentSymbol', N);
  // Applied in order: each range refers to the text produced by the previous change.
  w.change(N, [{range: w.range(0, 0, 0, 0), text: '// \u{1F600}\u{1F600}\r\n'}, {range: w.range(10, 49, 10, 49), text: '/* \u{1F600} */ '}, {range: w.range(4, 2, 4, 5), text: '\u{1F600}\u{1F600}'}, {range: w.range(22, 0, 22, 0), text: 'BROKEN\r\n'}]);
  const text = w.doc(N).text.split('\r\n');
  assert.equal(text[10], '  function get() public view returns (uint256) { /* \u{1F600} */ return x + limit; }'); assert.equal(text[4], '//\u{1F600}\u{1F600} astral'); assert.equal(text[22], 'BROKEN');
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); w.historical();
  assert.deepEqual(w.span(N, 'return x + limit', 0, 'x'), w.range(10, 65, 10, 66)); assert.deepEqual(w.place(...X).range, w.range(7, 17, 7, 18));
  assert.deepEqual((await w.request('hover', N, {position: {line: 10, character: 65}})).range, w.range(10, 65, 10, 66));
  assert.equal(await w.request('hover', N, {position: {line: 10, character: 63}}), null);
  assert.deepEqual((await w.request('documentHighlight', N, {position: {line: 10, character: 66}})).map(h => h.range).sort((p, q) => p.start.line - q.start.line),
    [w.place(...X), w.place('return x + limit', 0, 'x'), w.place('if (x > 0)', 0, 'x'), w.place('pick(x)', 0, 'x'), w.place('x = v;', 0, 'x'), w.place('x = v + 1', 0, 'x')].map(p => p.range));
  const store0 = (await w.request('documentSymbol', N))[0];
  assert.deepEqual(store0.selectionRange, w.span(N, 'contract Store', 0, 'Store')); assert.deepEqual(store0.range.start, {line: 5, character: 0}); assert.deepEqual(store0.range.end, {line: 21, character: 1});
  // An invalid later change rejects the whole notification; nothing is half applied.
  const before = w.doc(N).text, version = w.doc(N).version, kept = structuredClone(w.doc(N).lookup);
  assert.throws(() => w.change(N, [{range: w.range(0, 0, 0, 0), text: 'x'}, {range: w.range(999, 0, 999, 0), text: 'y'}]));
  assert.equal(w.doc(N).text, before); assert.equal(w.doc(N).version, version); assert.deepEqual(w.doc(N).lookup, kept);
});
test('scenario:lookup-conservative-invalidation: edited names, crossed declarations, whole-buffer replacement and newly exposed or declared names retire bindings', async t => {
  const use = ['return x + limit', 0, 7];
  // The declaration name is retyped in place.
  const a = open(t); await a.edit(a.put(...X, 'y'));
  assert.equal(await a.define(...use), null); assert.deepEqual(await a.request('references', N, {position: a.at(N, ...use)}), []);
  // The declaration is deleted.
  const b = open(t); await b.edit(b.del('  uint256 public x;\r\n', 0, '  uint256 public x;\r\n')); assert.equal(await b.define(...use), null);
  // The whole buffer is replaced, even by nearly identical text.
  const c = open(t); await c.request('documentSymbol', N); c.replace(N, store[N] + 'BROKEN\r\n');
  assert.equal(c.doc(N).lookup, null); assert.equal(await c.define(...use), null);
  // Removing a comment marker exposes `uint256 x = 7;`: later uses now bind to that local.
  const d = open(t); await d.edit(d.del('// uint256 x = 7;', 0, '// '));
  assert.equal(await d.define('if (x > 0)', 0, 4), null); assert.equal(await d.define('pick(x)', 0, 5), null); d.historical();
  const fresh = open(t); fresh.change(N, [fresh.del('// uint256 x = 7;', 0, '// ')]);
  assert.deepEqual(await fresh.define('if (x > 0)', 0, 4), fresh.place('uint256 x = 7', 0, 'x')); assert.ok(fresh.doc(N).index);
  // A type typed before a use turns it into a declaration that shadows the next use.
  const e = open(t); await e.edit(e.ins('x = v;', 0, 0, 'uint256 '));
  assert.equal(await e.define('x = v + 1', 0, 0), null); assert.equal(await e.define('x = v;', 0, 0), null);
  const fresh2 = open(t); fresh2.change(N, [fresh2.ins('x = v;', 0, 0, 'uint256 ')]);
  assert.deepEqual(await fresh2.define('x = v + 1', 0, 0), fresh2.place('uint256 x = v;', 0, 'x'));
  // A touched declaration header voids everything; otherwise names the edit never touched keep their bindings.
  for (const w of [a, b]) assert.equal(w.doc(N).lookup, null);
  for (const w of [d, e]) assert.deepEqual(await w.define('small); }', 0, 0), w.place('bool small', 0, 'small'));
});
// A second subject for scopes and names the first one does not contain.
function openScopes(t) {
  const S = 'Scopes.sol', w = workspace({[S]: scopes}); t.after(() => w.dispose()); w.open(S);
  w.cut = (needle, word, text = '') => ({range: {start: w.at(S, needle, 0, needle.lastIndexOf(word)), end: w.at(S, needle, 0, needle.lastIndexOf(word) + word.length)}, text});
  w.define = (needle, delta) => w.request('definition', S, {position: w.at(S, needle, 0, delta)});
  // Changes are listed lowest in the file first; the break goes after the last token.
  w.edit = async (...changes) => { await w.request('documentSymbol', S); const end = {line: w.doc(S).text.split('\n').length - 1, character: 0}; w.change(S, [{range: {start: end, end}, text: 'BROKEN\n'}, ...changes]); };
  return {w, S};
}
test('scenario:lookup-conservative-invalidation: a for-init scope removed without touching a brace, and a name our keyword list rejects, retire their bindings', async t => {
  // `for (uint256 i = 0; ; ) {}` becomes `uint256 i = 0;`: the later `i = 5` now binds to that local.
  const unwrap = w => [w.cut('; ; ) {}', '; ; ) {}', ';'), w.cut('for (uint256 i', 'for (')];
  const {w, S} = openScopes(t); assert.deepEqual(await w.define('i = 5', 0), {uri: w.uri(S), range: w.span(S, 'uint256 i;', 0, 'i')});
  await w.edit(...unwrap(w));
  assert.equal(await w.define('i = 5', 0), null); assert.equal(w.doc(S).index, null); assert.equal(w.doc(S).lookup, null);
  const fresh = openScopes(t).w; fresh.change(S, unwrap(fresh));
  assert.deepEqual(await fresh.define('i = 5', 0), {uri: fresh.uri(S), range: fresh.span(S, 'uint256 i = 0', 0, 'i')}); assert.ok(fresh.doc(S).index);
  // Deleting an unbraced loop body pulls the next statement, and its `i`, into the loop scope.
  const body = openScopes(t).w; assert.deepEqual(await body.define('return i', 7), {uri: body.uri(S), range: body.span(S, 'uint256 i;', 0, 'i')});
  await body.edit(body.cut('y += 1;', 'y += 1;'));
  assert.equal(await body.define('return i', 7), null); assert.equal(body.doc(S).index, null);
  const fresh3 = openScopes(t).w; fresh3.change(S, [fresh3.cut('y += 1;', 'y += 1;')]);
  assert.deepEqual(await fresh3.define('return i', 7), {uri: fresh3.uri(S), range: {start: fresh3.at(S, '(uint256 i = 0; i < n', 0, 9), end: fresh3.at(S, '(uint256 i = 0; i < n', 0, 10)}});
  // `from` is a legal Solidity name: uncommenting its local declaration must retire it too.
  const named = openScopes(t).w; await named.edit(named.cut('// uint256 from', '// '));
  assert.equal(await named.define('return from', 7), null); assert.equal(named.doc(S).index, null);
  assert.deepEqual(await named.define('y = 1', 0), {uri: named.uri(S), range: named.span(S, 'uint256 y', 0, 'y')});
  const fresh2 = openScopes(t).w; fresh2.change(S, [fresh2.cut('// uint256 from', '// ')]);
  assert.deepEqual(await fresh2.define('return from', 7), {uri: fresh2.uri(S), range: fresh2.span(S, 'uint256 from = 7', 0, 'from')});
});
test('scenario:lookup-structural-provenance: the outdated outline drops members whose enclosing declaration was closed above them', async t => {
  const {w, S} = openScopes(t); const at = w.at(S, '  struct S');
  await w.edit({range: {start: at, end: at}, text: '}\ncontract D {\n'});
  const symbols = await w.request('documentSymbol', S); assert.equal(w.doc(S).index, null);
  assert.deepEqual(symbols.map(s => [s.name, s.children.map(c => c.name)]), [['Scopes', ['i', 'from', 'y']]]);
});
test('scenario:lookup-proof-edit-isolation: historical lookups grant no rename or verification authority, and specification-comment edits disturb nothing', async t => {
  const w = open(t); await w.request('documentSymbol', N);
  const entries = w.doc(N).lookup.entries.length, declarations = w.doc(N).lookup.declarations.length;
  // The specification comment is rewritten, mentioning x and limit; no code token changes.
  await w.edit(w.put('ensures \\result == x + limit', 0, '\\result == x + limit', '\\result >= x'));
  const point = {position: w.at(N, 'return x + limit', 0, 7)};
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); w.historical();
  assert.equal(w.doc(N).lookup.entries.length, entries); assert.equal(w.doc(N).lookup.declarations.length, declarations);
  assert.equal(await w.request('prepareRename', N, point), null);
  assert.equal(await w.request('rename', N, {...point, newName: 'renamed'}), null);
  assert.equal(await w.request('signatureHelp', N, {position: w.at(N, 'pick(small)', 0, 5)}), null);
  assert.equal(w.doc(N).report, null); assert.equal(w.doc(N).compiled, null); assert.equal(w.doc(N).verifyPromise ?? null, null);
  assert.deepEqual(w.events.filter(e => e.method === 'solidityLean/report'), []);
  // The exported surface is read-only data plus three functions.
  assert.deepEqual(Object.keys(lookup).sort(), ['methods', 'migrate', 'query', 'snapshot']);
  assert.deepEqual([...lookup.methods].sort(), ['textDocument/definition', 'textDocument/documentHighlight', 'textDocument/documentSymbol', 'textDocument/hover', 'textDocument/references']);
  for (const method of ['textDocument/rename', 'textDocument/prepareRename', 'textDocument/codeAction', 'textDocument/formatting', 'solidityLean/verify']) assert.equal(lookup.query(w.doc(N).lookup, method, point), null);
  // A query cannot change the state it reads.
  const state = w.doc(N).lookup, frozen = JSON.stringify(state), answer = lookup.query(state, 'textDocument/definition', point); answer.range.start.line = 999;
  assert.equal(JSON.stringify(state), frozen);
});
test('scenario:lookup-close-reopen-config: close and reopen, a configuration reset and a new backend generation never revive historical lookups', async t => {
  const use = ['return x + limit', 0, 7];
  const a = open(t); await a.edit(); assert.deepEqual(await a.define(...use), a.place(...X));
  const text = a.doc(N).text, version = a.doc(N).version;
  a.close(N); a.open(N, text, version);
  assert.equal(a.doc(N).lookup ?? null, null); assert.equal(await a.define(...use), null); assert.deepEqual(await a.request('documentSymbol', N), []);
  const b = open(t); await b.edit(); assert.deepEqual(await b.define(...use), b.place(...X));
  await b.service.reset({...b.service.settings, timeoutMs: 1234});
  assert.equal(b.doc(N).lookup, null); assert.equal(await b.define(...use), null);
  const c = open(t); await c.edit(); assert.deepEqual(await c.define(...use), c.place(...X));
  c.state.generation = 'rebuilt backend';
  assert.equal(await c.define(...use), null); assert.equal(c.doc(N).lookup, null);
});
test('scenario:lookup-cancel-stale-generation: cancelled, superseded and wrongly versioned requests get an error, never a historical answer', async t => {
  const w = open(t); await w.edit();
  const position = w.at(N, 'return x + limit', 0, 7), uri = w.uri(N), version = w.doc(N).version;
  const aborted = new AbortController(); aborted.abort();
  await assert.rejects(w.request('definition', N, {position}, aborted.signal), {code: -32800});
  await assert.rejects(w.service.language('textDocument/definition', {textDocument: {uri, version: version - 1}, position}), {code: -32801});
  await assert.rejects(w.service.language('textDocument/definition', {textDocument: {uri, version: version + 1}, position}), {code: -32801});
  // Cancelled while the compiler is still being asked.
  const later = new AbortController(), cancelled = w.request('definition', N, {position}, later.signal); later.abort();
  await assert.rejects(cancelled, {code: -32800});
  // A newer document version arrives while the request waits.
  const superseded = w.request('definition', N, {position}); w.change(N, [{range: w.range(0, 0, 0, 0), text: '// newer\r\n'}]);
  await assert.rejects(superseded, {code: -32801});
  // The newer version still has its own, relocated historical answer.
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); assert.equal(w.place(...X).range.start.line, 7);
});
test('scenario:lookup-lexical-context-invalidation: comments, strings and new qualifiers around unchanged text retire its bindings', async t => {
  const use = ['return x + limit', 0, 7];
  // An opened block comment swallows the rest of the file.
  const a = open(t); await a.edit(a.ins('return x + limit', 0, 0, '/* '));
  assert.equal(await a.define(...use), null); assert.equal(await a.define('pick(x)', 0, 5), null);
  assert.equal(await a.define('internal slot', 0, 9), null); assert.equal(a.doc(N).lookup, null); assert.deepEqual(await a.request('documentSymbol', N), []);
  // A line comment hides one use; the others keep answering.
  const b = open(t); await b.edit(b.ins('return slot.value', 0, 0, '// '));
  assert.equal(await b.define('slot.value', 0, 0), null); assert.equal(await b.define('pick(x)', 0, 5), null);
  // Names on the hidden line are retired everywhere, since hiding a declaration would rebind them.
  assert.equal(await b.define(...use), null);
  // An opened string literal.
  const c = open(t); await c.edit(c.ins('return x + limit', 0, 7, '"'));
  assert.equal(await c.define('"x + limit', 0, 1), null);
  // A qualifier typed directly before the name, and one separated by spaces and a comment.
  const d = open(t); await d.edit(d.ins('return x + limit', 0, 7, 'slot.'));
  assert.equal(await d.define('slot.x + limit', 0, 5), null);
  const e = open(t); await e.edit(e.ins('return x + limit', 0, 7, 'slot . /* c */ '));
  assert.equal(await e.define('/* c */ x + limit', 0, 8), null);
  for (const w of [b, d, e]) assert.deepEqual(await w.define('return a;', 0, 7), w.place('pick(uint256 a)', 0, 'a'));
});
test('scenario:lookup-structural-provenance: a changed enclosing scope retires the bindings inside it and only those', async t => {
  // A new block opened at the start of a function body, far before the use.
  const a = open(t); await a.edit(a.ins('    bool small = true;', 0, 0, '    {\r\n'));
  for (const use of [['if (x > 0)', 0, 4], ['pick(small)', 0, 5], ['pick(small)', 0, 0], ['slot.value', 0, 5]]) assert.equal(await a.define(...use), null, use[0]);
  // Everything before the new brace is untouched; everything after it sits in a different scope chain.
  assert.deepEqual(await a.define('return x + limit', 0, 7), a.place(...X)); assert.equal(await a.define('x = v + 1', 0, 0), null);
  // The contract's own closing brace moves above the last functions.
  const b = open(t); await b.edit(b.ins('  function set', 0, 0, '}\r\n'));
  assert.equal(await b.define('x = v + 1', 0, 0), null); assert.deepEqual(await b.define('return x + limit', 0, 7), b.place(...X));
});
test('scenario:lookup-moved-block-binding: text moved to another scope has no historical binding at its new place', async t => {
  const w = open(t), block = '    if (x > 0) { return pick(small); }\r\n';
  // One notification: paste into second(), then cut from use().
  await w.edit(w.del(block, 0, block), w.ins('{ return 2; }', 0, 1, '\r\n' + block + '   '));
  assert.equal(w.doc(N).text.split(block).length, 2);
  for (const use of [['if (x > 0)', 0, 4], ['pick(small)', 0, 0], ['pick(small)', 0, 5]]) assert.equal(await w.define(...use), null, use[0]);
  assert.deepEqual(await w.request('references', N, {position: w.at(N, 'pick(small)', 0, 5)}), []);
  // Names the moved text mentions are retired everywhere; untouched names still answer.
  assert.equal(await w.define('return x + limit', 0, 7), null);
  assert.deepEqual(await w.define('slot.value', 0, 5), null); assert.deepEqual(await w.define('return a;', 0, 7), w.place('pick(uint256 a)', 0, 'a'));
});
test('scenario:lookup-overload-expression-provenance: a call keeps its overload only while its whole expression is unchanged', async t => {
  const narrow = w => w.place('function pick(bool a)', 0, 'pick'), wide = w => w.place('function pick(uint256 a)', 0, 'pick');
  const base = open(t); assert.deepEqual(await base.define('pick(small)', 0, 0), narrow(base)); assert.deepEqual(await base.define('pick(x)', 0, 0), wide(base));
  // Untouched calls keep their compiler-chosen overloads through an unrelated broken edit.
  const a = open(t); await a.edit(); assert.deepEqual(await a.define('pick(small)', 0, 0), narrow(a)); assert.deepEqual(await a.define('pick(x)', 0, 0), wide(a));
  // The argument changes: the recorded compiler now picks the other overload, history says nothing.
  const b = open(t); await b.edit(b.put('pick(small)', 0, 'small', 'x'));
  assert.equal(await b.define('return pick(x); }', 0, 7), null);
  const fresh = open(t); fresh.change(N, [fresh.put('pick(small)', 0, 'small', 'x')]); assert.deepEqual(await fresh.define('return pick(x); }', 0, 7), wide(fresh));
  // The argument grows without retyping any old token.
  const c = open(t); await c.edit(c.ins('pick(small)', 0, 10, ' || small'));
  assert.equal(await c.define('pick(small || small)', 0, 0), null); assert.deepEqual(await c.define('pick(x)', 0, 0), wide(c));
  // The callee gains a qualifier.
  const d = open(t); await d.edit(d.ins('pick(small)', 0, 0, 'Store.'));
  assert.equal(await d.define('Store.pick(small)', 0, 6), null);
});
test('scenario:lookup-declaration-header-invalidation: a changed declaration type, signature or inheritance list voids every historical lookup', async t => {
  for (const edit of [w => w.put('bool small', 0, 'bool', 'uint256'), w => w.put('function pick(bool a)', 0, 'bool', 'uint8'), w => w.put('contract Store is Dep', 0, ' is Dep', ''),
    w => w.put('Slot internal slot', 0, 'internal', 'private'), w => w.ins('function get() public view', 0, 26, ' virtual'), w => w.put('struct Slot { uint256 value; }', 0, 'uint256', 'uint8')]) {
    const w = open(t); await w.edit(edit(w));
    assert.equal(w.doc(N).lookup, null);
    assert.equal(await w.define('x = v + 1', 0, 0), null); assert.deepEqual(await w.request('documentSymbol', N), []);
  }
  // A body edit leaves headers intact and lookups alive.
  const w = open(t); await w.edit(w.put('return 2;', 0, '2', '3'));
  assert.deepEqual(await w.define('x = v + 1', 0, 0), w.place(...X));
});
test('scenario:lookup-receiver-shadow-provenance: a newly declared receiver name retires member lookups through it', async t => {
  const w = open(t); await w.edit(w.ins('    bool small = true;', 0, 0, '    Other memory slot;\r\n'));
  assert.equal(await w.define('slot.value', 0, 5), null); assert.equal(await w.define('slot.value', 0, 0), null);
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X));
  // Without the shadow the member still resolves historically.
  const plain = open(t); await plain.edit(); assert.deepEqual(await plain.define('slot.value', 0, 5), plain.place('uint256 value', 0, 'value'));
});
test('scenario:lookup-same-depth-brace-identity: retyping an enclosing brace retires what it encloses even though depth and text are equal', async t => {
  const w = open(t); await w.edit(w.put('if (x > 0) {', 0, '{', '{'));
  assert.equal(w.doc(N).text, store[N] + 'BROKEN\r\n');
  for (const use of [['pick(small)', 0, 0], ['pick(small)', 0, 5]]) assert.equal(await w.define(...use), null, use[0]);
  // Outside that block, before and after it, nothing is disturbed.
  assert.deepEqual(await w.define('if (x > 0)', 0, 4), w.place(...X)); assert.deepEqual(await w.define('slot.value', 0, 5), w.place('uint256 value', 0, 'value'));
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); assert.deepEqual(await w.define('x = v + 1', 0, 0), w.place(...X));
  // The contract brace encloses everything.
  const all = open(t); await all.edit(all.put('contract Store is Dep {', 0, '{', '{'));
  for (const use of [['return x + limit', 0, 7], ['x = v + 1', 0, 0], ['slot.value', 0, 5]]) assert.equal(await all.define(...use), null, use[0]);
});

// Overhead: migration work per change must not grow with the number of full-text scans.
function synthetic(count, depth = 0) {
  const uri = 'file:///synthetic.sol', r = (line, a, b) => ({start: {line, character: a}, end: {line, character: b}});
  const declarations = [], entries = [], symbols = [], bindingInputs = [], lines = Array(depth).fill('{');
  for (let i = 0; i < count; i++) {
    const name = 'x' + i, at = r(i + depth, 5, 5 + name.length), whole = r(i + depth, 0, 6 + name.length);
    lines.push('uint ' + name + ';'); bindingInputs.push(whole);
    declarations.push({id: i, name, description: name, location: {uri, range: at}, whole, nameText: name, scopes: []});
    entries.push({target: i, range: at, context: at, names: [name], scopes: []}); symbols.push({name, detail: 'variable', kind: 13, range: whole, selectionRange: at, children: []});
  }
  return {text: [...lines, ...Array(depth).fill('}')].join('\n') + '\n', state: {uri, version: 1, generation: 'synthetic', declarations, entries, symbols, bindingInputs, dependencies: {files: {}}, outdated: false}};
}
function scans(count, depth) {
  const {text, state} = synthetic(count, depth), original = solidityText.tokens; let calls = 0, characters = 0;
  solidityText.tokens = value => { calls++; characters += value.length; return original(value); };
  try {
    const next = lookup.migrate(state, text, [{range: {start: {line: 0, character: 0}, end: {line: 0, character: 0}}, text: '// incomplete\n'}], 2);
    const answer = lookup.query(next, 'textDocument/definition', {position: {line: count + depth, character: 5}});
    return {calls, perCharacter: characters / text.length, next, answer, size: JSON.stringify(next).length / JSON.stringify(state).length};
  } finally { solidityText.tokens = original; }
}
test('scenario:lookup-metadata-overhead: one change costs a fixed number of text scans and keeps metadata size, whatever the record count', () => {
  const small = scans(100, 0), large = scans(4000, 0);
  assert.equal(small.calls, large.calls); assert.ok(large.calls <= 8, 'full-text scans per change: ' + large.calls);
  assert.ok(large.perCharacter < 5 && Math.abs(large.perCharacter - small.perCharacter) < 0.5);
  assert.equal(large.next.entries.length, 4000); assert.equal(large.next.declarations.length, 4000); assert.equal(large.next.symbols.length, 4000);
  assert.deepEqual(large.answer, {uri: 'file:///synthetic.sol', range: {start: {line: 4000, character: 5}, end: {line: 4000, character: 10}}});
  // Migrated metadata is the old metadata relocated: no growth beyond the marker text.
  assert.ok(large.size < 1.1, 'metadata growth ' + large.size);
  // The input state is never mutated.
  const {text, state} = synthetic(50), frozen = JSON.stringify(state); lookup.migrate(state, text, [{range: {start: {line: 3, character: 0}, end: {line: 4, character: 0}}, text: ''}], 2); assert.equal(JSON.stringify(state), frozen);
});
test('scenario:lookup-nested-metadata-overhead: deep brace nesting adds no text scans and keeps every nested binding exact', () => {
  const flat = scans(1000, 0), nested = scans(1000, 128);
  assert.equal(nested.calls, flat.calls); assert.ok(nested.perCharacter < 5);
  assert.equal(nested.next.entries.length, 1000);
  assert.deepEqual(nested.answer, {uri: 'file:///synthetic.sol', range: {start: {line: 1128, character: 5}, end: {line: 1128, character: 9}}});
  assert.deepEqual(nested.next.entries[0].range, {start: {line: 129, character: 5}, end: {line: 129, character: 7}});
  // An edit to the innermost brace retires all thousand nested bindings at once.
  const {text, state} = synthetic(1000, 128);
  const retyped = lookup.migrate(state, text, [{range: {start: {line: 127, character: 0}, end: {line: 127, character: 1}}, text: '{'}], 2);
  assert.equal(retyped.entries.length, 0); assert.equal(lookup.query(retyped, 'textDocument/definition', {position: {line: 500, character: 5}}), null);
});
test('behavior:symbol-lookup-and-diagnostic-migration: lookups and proof diagnostics migrate together through one edit and are replaced together by the next successful compilation', async t => {
  const w = open(t); await w.request('documentSymbol', N);
  const diagnostic = {range: w.span(N, 'function second', 0, 'second'), severity: 1, source: 'solidity-lean', message: 'proof obligation failed'};
  w.doc(N).verificationDiagnostics = [structuredClone(diagnostic)];
  w.change(N, [w.ins('  function second', 0, 0, '  function incomplete( {\r\n')]);
  const published = () => w.events.filter(e => e.method === 'textDocument/publishDiagnostics' && e.params.uri === w.uri(N)).at(-1).params;
  // Immediately after the edit, before any compiler answer: both are already relocated.
  assert.deepEqual(w.doc(N).verificationDiagnostics.map(d => d.range), [w.span(N, 'function second', 0, 'second')]);
  assert.equal(w.doc(N).verificationDiagnostics[0].range.start.line, 20);
  assert.deepEqual(published().diagnostics.map(d => d.range), [w.span(N, 'function second', 0, 'second')]); assert.equal(published().version, 2);
  assert.deepEqual(await w.define('return x + limit', 0, 7), w.place(...X)); w.historical();
  // The compiler's own error for the incomplete text is published next to the migrated, marked proof diagnostic.
  assert.equal(published().diagnostics.length, 2); assert.ok(published().diagnostics.some(d => d.severity === 1 && !d.message.startsWith('Outdated')));
  assert.ok(published().diagnostics.some(d => d.message === 'Outdated: proof obligation failed' && d.range.start.line === 20));
  // Repairing the text: current compiler lookups, no Outdated marker.
  w.change(N, [w.put('  function incomplete( {\r\n', 0, '  function incomplete( {\r\n', '')]);
  const hover = await w.request('hover', N, {position: w.at(N, 'return x + limit', 0, 7)});
  assert.equal(hover.contents.kind, 'markdown'); assert.ok(!hover.contents.value.includes('Outdated'));
  assert.ok((await w.request('documentSymbol', N))[0].children.every(s => !s.detail.startsWith('Outdated')));
});
