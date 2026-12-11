// behavior:stdlib-and-refinement-navigation
// Refinement (override and inheritance) navigation and library-source navigation,
// served from recorded pinned-compiler output. No verification or rendered-UI claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {token, tokenSettings} = require('./sources.cjs');
const navigation = require('../../../src/server-features/navigation.cjs');
const client = require('../../../src/features/navigation.cjs');

function fixture(t, options = {}) {
  const w = workspace(token, {settings: tokenSettings, ...options});
  t.after(() => w.dispose());
  const handler = navigation.createHandler(w.service);
  let id = 0;
  w.refine = (direction, name, position, extra = {}) => handler({textDocument: {uri: w.uri(name), version: w.doc(name).version}, position, direction, ...extra}, ++id);
  w.target = (name, needle, nth, word) => ({uri: w.uri(name), range: w.span(name, needle, nth, word)});
  return w;
}
const places = items => items.map(({uri, range}) => ({uri, range}));

test('behavior:stdlib-and-refinement-navigation: an override opens the declarations it refines, nearest first, across files', async t => {
  const w = fixture(t); w.open('Leaf.sol');
  const result = await w.refine('refined', 'Leaf.sol', w.at('Leaf.sol', 'function bump', 0, 9));
  assert.deepEqual(result, [
    {...w.target('Main.sol', 'function bump(uint256 by)', 0, 'bump'), name: 'bump', kind: 'FunctionDefinition', container: 'Main'},
    {...w.target('Base.sol', 'function bump', 0, 'bump'), name: 'bump', kind: 'FunctionDefinition', container: 'Base'}
  ]);
  // The same answer from a use of the override, not only from its declaration.
  w.open('Main.sol');
  assert.deepEqual(places(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'bump(a + b)'))), [w.target('Base.sol', 'function bump', 0, 'bump')]);
});
test('behavior:stdlib-and-refinement-navigation: modifiers, public state variables and contracts follow compiler override facts', async t => {
  const w = fixture(t); w.open('Main.sol');
  assert.deepEqual(places(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'modifier guarded', 0, 9))), [w.target('Base.sol', 'modifier guarded', 0, 'guarded')]);
  assert.deepEqual(places(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'override total', 0, 9))), [w.target('Base.sol', 'function total', 0, 'total')]);
  // C3 linearization order, including the remapped library contract.
  assert.deepEqual(places(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'contract Main', 0, 9))),
    [w.target('vendor/oz/Ownable.sol', 'contract Ownable', 0, 'Ownable'), w.target('Base.sol', 'contract Base', 0, 'Base'), w.target('Base.sol', 'interface IToken', 0, 'IToken')]);
  // The two-argument overload refines nothing; a parameter is not refinable.
  assert.deepEqual(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'function bump(uint256 a', 0, 9)), []);
  assert.deepEqual(await w.refine('refined', 'Main.sol', w.at('Main.sol', 'uint256 a', 0, 8)), []);
  assert.deepEqual(await w.refine('refined', 'Main.sol', {line: 0, character: 3}), []);
});
test('behavior:stdlib-and-refinement-navigation: implementations are found in dependent workspace files the document never imported', async t => {
  const w = fixture(t); w.open('Base.sol');
  assert.deepEqual(await w.refine('refining', 'Base.sol', w.at('Base.sol', 'function bump', 0, 9)), [
    {...w.target('Leaf.sol', 'function bump', 0, 'bump'), name: 'bump', kind: 'FunctionDefinition', container: 'Leaf'},
    {...w.target('Main.sol', 'function bump(uint256 by)', 0, 'bump'), name: 'bump', kind: 'FunctionDefinition', container: 'Main'}
  ]);
  assert.deepEqual(places(await w.refine('refining', 'Base.sol', w.at('Base.sol', 'function total', 0, 9))), [w.target('Main.sol', 'override total', 0, 'total')]);
  assert.deepEqual(places(await w.refine('refining', 'Base.sol', w.at('Base.sol', 'interface IToken', 0, 10))),
    [w.target('Base.sol', 'contract Base', 0, 'Base'), w.target('Leaf.sol', 'contract Leaf', 0, 'Leaf'), w.target('Main.sol', 'contract Main', 0, 'Main')]);
  assert.deepEqual(places(await w.refine('refining', 'Base.sol', w.at('Base.sol', 'modifier guarded', 0, 9))), [w.target('Main.sol', 'modifier guarded', 0, 'guarded')]);
});
test('behavior:stdlib-and-refinement-navigation: an unsaved dependent buffer overrides disk and no project root keeps the search local', async t => {
  const w = fixture(t); w.open('Base.sol'); w.open('Leaf.sol');
  w.replace('Leaf.sol', token['Leaf.sol'].replace('contract Leaf is Main {', 'contract Leaf is Main {\n '));
  assert.deepEqual(places(await w.refine('refining', 'Base.sol', w.at('Base.sol', 'function bump', 0, 9)))[0], w.target('Leaf.sol', 'function bump', 0, 'bump'));
  assert.equal(w.target('Leaf.sol', 'function bump', 0, 'bump').range.start.line, 4);
  const local = fixture(t, {projectRoot: false}); local.open('Base.sol');
  assert.deepEqual(await local.refine('refining', 'Base.sol', local.at('Base.sol', 'function bump', 0, 9)), []);
  assert.deepEqual(places(await local.refine('refining', 'Base.sol', local.at('Base.sol', 'interface IToken', 0, 10))), [local.target('Base.sol', 'contract Base', 0, 'Base')]);
});
test('behavior:stdlib-and-refinement-navigation: definitions and refinements resolve into include-path and remapped library files', async t => {
  const w = fixture(t); w.open('Main.sol');
  assert.deepEqual(await w.request('definition', 'Main.sol', {position: w.at('Main.sol', 'total.add', 0, 6)}), w.target('lib/math/SafeMath.sol', 'function add', 0, 'add'));
  assert.deepEqual(await w.request('definition', 'Main.sol', {position: w.at('Main.sol', 'public onlyOwner', 0, 7)}), w.target('vendor/oz/Ownable.sol', 'modifier onlyOwner', 0, 'onlyOwner'));
  assert.deepEqual(await w.request('definition', 'Main.sol', {position: w.at('Main.sol', 'using SafeMath', 0, 6)}), w.target('lib/math/SafeMath.sol', 'library SafeMath', 0, 'SafeMath'));
  // From inside the library file: its dependents implement it.
  w.open('vendor/oz/Ownable.sol');
  assert.deepEqual(places(await w.refine('refining', 'vendor/oz/Ownable.sol', w.at('vendor/oz/Ownable.sol', 'contract Ownable', 0, 9))),
    [w.target('Leaf.sol', 'contract Leaf', 0, 'Leaf'), w.target('Main.sol', 'contract Main', 0, 'Main')]);
  for (const item of await w.refine('refined', 'Main.sol', w.at('Main.sol', 'contract Main', 0, 9))) assert.ok(item.uri.startsWith('file://') && path.isAbsolute(new URL(item.uri).pathname));
});
test('behavior:stdlib-and-refinement-navigation: stale, invalid, cancelled and failed-compilation requests never answer from old facts', async t => {
  const w = fixture(t); w.open('Leaf.sol');
  const point = w.at('Leaf.sol', 'function bump', 0, 9);
  assert.equal((await w.refine('refined', 'Leaf.sol', point)).length, 2);
  const handler = navigation.createHandler(w.service), ref = {uri: w.uri('Leaf.sol'), version: 1};
  await assert.rejects(handler({textDocument: {...ref, version: 2}, position: point, direction: 'refined'}, 90), {code: -32801});
  await assert.rejects(handler({textDocument: {uri: w.uri('Main.sol'), version: 1}, position: point, direction: 'refined'}, 91), {code: -32801});
  await assert.rejects(handler({textDocument: ref, position: point, direction: 'sideways'}, 92), {code: -32602});
  await assert.rejects(handler({textDocument: ref, position: {line: -1, character: 0}, direction: 'refined'}, 93), {code: -32602});
  const pending = handler({textDocument: ref, position: point, direction: 'refining'}, 94); w.service.requests.get(94).abort();
  await assert.rejects(pending, {code: -32800}); assert.equal(w.service.requests.size, 0);
  // An edit that leaves the override in place but breaks compilation: historical lookup
  // still answers definition, refinement must not.
  w.change('Leaf.sol', [{range: w.range(3, 0, 3, 0), text: 'contract Broken {\n'}]);
  assert.ok(w.doc('Leaf.sol').lookup?.outdated);
  assert.deepEqual(await w.refine('refined', 'Leaf.sol', point), []);
  assert.equal(w.doc('Leaf.sol').index, null);
  // A dependency edit while the answer is computed is refused, not served.
  const v = fixture(t); v.open('Base.sol'); const run = v.service.workspaceIndices.bind(v.service);
  v.service.workspaceIndices = async (...args) => { const result = await run(...args); v.replace('Base.sol', token['Base.sol'] + '\n'); return result; };
  await assert.rejects(v.refine('refining', 'Base.sol', v.at('Base.sol', 'function bump', 0, 9)), {code: -32801});
});
test('behavior:stdlib-and-refinement-navigation: the request is discovered by the server feature registry', async t => {
  const w = fixture(t), handlers = new Map(), peer = {closed: false, requests: handlers, notify() {}, onRequest: (method, handler) => handlers.set(method, handler)};
  const registry = await require('../../../src/server-features/index.cjs').register(peer, w.service);
  t.after(() => registry.dispose());
  assert.ok(registry.requests.includes(navigation.METHOD)); assert.equal(client.METHOD, navigation.METHOD);
  w.open('Leaf.sol');
  const result = await handlers.get(navigation.METHOD)({textDocument: {uri: w.uri('Leaf.sol'), version: 1}, position: w.at('Leaf.sol', 'function bump', 0, 9), direction: 'refined'}, 1);
  assert.equal(result.length, 2);
});

// Editor side: Go to Declaration / Go to Implementations providers.
function editor(t, respond) {
  const registered = {}, logs = [], requests = [], listeners = new Set();
  class Range { constructor(a, b, c, d) { this.start = {line: a, character: b}; this.end = {line: c, character: d}; } }
  class Location { constructor(uri, range) { this.uri = uri; this.range = range; } }
  const vscode = {Range, Location, Uri: {parse: value => ({scheme: new URL(value).protocol.slice(0, -1), toString: () => value})}, workspace: {isTrusted: true},
    languages: {registerDeclarationProvider(selector, provider) { registered.declaration = {selector, provider}; return {dispose() { delete registered.declaration; }}; },
      registerImplementationProvider(selector, provider) { registered.implementation = {selector, provider}; return {dispose() { delete registered.implementation; }}; }}};
  const doc = {uri: {scheme: 'file', fsPath: '/w/Leaf.sol', toString: () => 'file:///w/Leaf.sol'}, languageId: 'solidity', version: 4, isClosed: false, text: 'contract Leaf {}', getText() { return this.text; }};
  const token = {isCancellationRequested: false, onCancellationRequested(fn) { listeners.add(fn); return {dispose() { listeners.delete(fn); }}; }, cancel() { this.isCancellationRequested = true; for (const fn of [...listeners]) fn(); }};
  const feature = client.activate({subscriptions: []}, {vscode, output: {appendLine: line => logs.push(line)}, client: {request: async (method, document, params, options) => { requests.push({method, document, params, options}); return respond(params, options, doc); }}});
  t.after(() => feature.dispose());
  return {registered, logs, requests, doc, token, feature, listeners, vscode};
}
const item = (uri, line) => ({uri, range: {start: {line, character: 2}, end: {line, character: 6}}, name: 'bump', kind: 'FunctionDefinition', container: 'Main'});
test('behavior:stdlib-and-refinement-navigation: editor providers map both directions to file locations for Solidity files only', async t => {
  const e = editor(t, params => params.direction === 'refined' ? [item('file:///w/Main.sol', 9), item('file:///w/Base.sol', 6)] : [item('file:///w/Leaf.sol', 3)]);
  assert.deepEqual(e.registered.declaration.selector, {scheme: 'file', language: 'solidity', pattern: '**/*.sol'});
  const up = await e.registered.declaration.provider.provideDeclaration(e.doc, {line: 3, character: 40, extra: true}, e.token);
  assert.deepEqual(up.map(l => [l.uri.toString(), l.range.start.line, l.range.end.character]), [['file:///w/Main.sol', 9, 6], ['file:///w/Base.sol', 6, 6]]);
  assert.ok(up[0] instanceof e.vscode.Location && up[0].range instanceof e.vscode.Range);
  const down = await e.registered.implementation.provider.provideImplementation(e.doc, {line: 6, character: 12}, e.token);
  assert.deepEqual(down.map(l => l.uri.toString()), ['file:///w/Leaf.sol']);
  assert.deepEqual(e.requests.map(r => [r.method, r.params]), [[client.METHOD, {position: {line: 3, character: 40}, direction: 'refined'}], [client.METHOD, {position: {line: 6, character: 12}, direction: 'refining'}]]);
  assert.equal(e.listeners.size, 0);
  for (const other of [{...e.doc, languageId: 'lean4'}, {...e.doc, uri: {...e.doc.uri, scheme: 'untitled'}}, {...e.doc, isClosed: true}])
    assert.equal(await e.registered.declaration.provider.provideDeclaration(other, {line: 0, character: 0}, e.token), null);
  e.vscode.workspace.isTrusted = false;
  assert.equal(await e.registered.declaration.provider.provideDeclaration(e.doc, {line: 0, character: 0}, e.token), null);
  assert.equal(e.requests.length, 2); assert.deepEqual(e.logs, []);
});
test('behavior:stdlib-and-refinement-navigation: editor providers drop stale, cancelled and malformed answers without a modal error', async t => {
  let mode = 'edit';
  const e = editor(t, async (params, options, doc) => {
    if (mode === 'edit') { doc.version++; return [item('file:///w/Main.sol', 9)]; }
    if (mode === 'cancel') { e.token.cancel(); assert.equal(options.signal.aborted, true); throw Object.assign(new Error('Request cancelled'), {code: -32800}); }
    if (mode === 'stale') throw Object.assign(new Error('Document content changed'), {code: -32801});
    if (mode === 'virtual') return [item('untitled:Other', 1)];
    if (mode === 'shape') return [{uri: 'file:///w/Main.sol', range: {start: {line: 2, character: 4}, end: {line: 1, character: 0}}}];
    if (mode === 'error') throw new Error('compiler worker failed');
    return {not: 'a list'};
  });
  const ask = () => e.registered.declaration.provider.provideDeclaration(e.doc, {line: 1, character: 1}, e.token);
  assert.equal(await ask(), null); mode = 'stale'; assert.equal(await ask(), null); mode = 'cancel'; assert.equal(await ask(), null);
  assert.deepEqual(e.logs, []); e.token.isCancellationRequested = false;
  for (mode of ['virtual', 'shape', 'error', 'object']) assert.equal(await ask(), null);
  assert.deepEqual(e.logs, ['Refinement navigation: Refinement navigation target is not a file', 'Refinement navigation: Invalid refinement navigation response', 'Refinement navigation: compiler worker failed', 'Refinement navigation: Invalid refinement navigation response']);
  // Disposal aborts in-flight work and unregisters both providers.
  let release; mode = 'hold'; const held = editor(t, (params, options) => new Promise((resolve, reject) => { release = () => options.signal.aborted ? reject(Object.assign(new Error('Request cancelled'), {code: -32800})) : resolve([]); }));
  const waiting = held.registered.implementation.provider.provideImplementation(held.doc, {line: 0, character: 0}, held.token);
  await new Promise(resolve => setImmediate(resolve)); held.feature.dispose(); release();
  assert.equal(await waiting, null); assert.deepEqual(held.registered, {}); assert.deepEqual(held.logs, []);
});
test('behavior:stdlib-and-refinement-navigation: the editor feature is discovered by the feature registry', async t => {
  const registered = [], vscode = {commands: {registerCommand: () => ({dispose() {}})}, window: {showInformationMessage() {}}, workspace: {isTrusted: true, registerTextDocumentContentProvider: () => ({dispose() {}})},
    languages: new Proxy({}, {get: (_t, name) => (...args) => { registered.push(String(name)); void args; return {dispose() {}}; }}), extensions: {getExtension: () => undefined}};
  const registry = require('../../../src/features/index.cjs').create({subscriptions: []}, {vscode, client: {request: async () => []}, output: {appendLine() {}}});
  await registry.start({}); t.after(() => registry.dispose());
  assert.ok(registered.includes('registerDeclarationProvider') && registered.includes('registerImplementationProvider'));
});
