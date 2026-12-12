// Code lenses over live document state: compiler symbols before any report,
// and Cancel while a verification job covers the declaration.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {lenses, forDocument} = require('../../../src/server-features/code-lens.cjs');
const range = (line, from, to) => ({start: {line, character: from}, end: {line, character: to}});
const node = (id, name) => ({nodeType: 'FunctionDefinition', id, name, line: id});
function document(extra = {}) {
  const contract = {nodeType: 'ContractDefinition', name: 'C'}, nodes = [node(1, 'f'), node(5, 'g')];
  return {uri: 'file:///w/C.sol', version: 3, text: '\n\n\n\n\n\n\n', report: null,
    index: {nodes, parents: new Map(nodes.map(n => [n, contract])), nameRange: n => range(n.line, 11, 12), nodeRange: n => range(n.line, 2, 30)}, ...extra};
}
const service = doc => ({docs: new Map([[doc.uri, doc]])});
const titles = values => values.map(value => [value.range.start.line, value.command.title, value.command.command]);
const row = (id, name, status) => ({contract: 'C', function: name, signature: name + '()', sourceId: id, range: range(id, 2, 30), status, elapsedMs: 4});

test('an analysed document without a report offers Verify per compiler symbol, addressed by position', () => {
  const doc = document(), values = forDocument(service(doc), {textDocument: {uri: doc.uri, version: 3}});
  assert.deepEqual(titles(values), [[1, 'Verify', 'solidityLean.verifySymbol'], [5, 'Verify', 'solidityLean.verifySymbol']]);
  assert.deepEqual(values[0].command.arguments, [{uri: doc.uri, version: 3, position: {line: 1, character: 11}}]);
  assert.deepEqual(forDocument(service(doc), {textDocument: {uri: doc.uri, version: 2}}), [], 'a stale version gets nothing');
  assert.deepEqual(forDocument(service(document({index: null})), {textDocument: {uri: doc.uri}}), [], 'no analysis is started for lenses');
});

test('a running job replaces Verify by Cancel only on the declarations it covers', () => {
  const pick = selection => ({listing: false, contract: selection.contract, function: selection.function});
  const job = selection => ({verifyPromise: Promise.resolve(), verifyAbort: new AbortController(), verifySelection: pick(selection)});
  const one = document(job({contract: 'C', function: 'g'}));
  assert.deepEqual(titles(forDocument(service(one), {textDocument: {uri: one.uri}})), [[1, 'Verify', 'solidityLean.verifySymbol'], [5, 'Cancel', 'solidityLean.cancelVerifySymbol'], [5, 'verification in progress', '']]);
  const all = document({...job({}), report: {results: [row(1, 'f', 'proved'), row(5, 'g', 'error')], errors: []}});
  const values = forDocument(service(all), {textDocument: {uri: all.uri}});
  assert.deepEqual(titles(values), [[1, 'Cancel', 'solidityLean.cancelVerifySymbol'], [1, 'verification in progress', ''], [5, 'Cancel', 'solidityLean.cancelVerifySymbol'], [5, 'verification in progress', '']]);
  assert.deepEqual(values[2].command.arguments, [{uri: all.uri, version: 3, position: {line: 5, character: 11}}]);
  // A finished or aborted job, and a listing, leave the retained rows as they were.
  const aborted = job({}); aborted.verifyAbort.abort();
  for (const idle of [{verifyPromise: null, verifyAbort: new AbortController(), verifySelection: pick({})}, aborted, {...job({}), verifySelection: {listing: true}}]) {
    const doc = document({...idle, report: all.report});
    assert.deepEqual(titles(forDocument(service(doc), {textDocument: {uri: doc.uri}})), [[1, 'Verify', 'solidityLean.codeLens.verify'], [1, 'proved (4 ms)', ''], [5, 'Verify', 'solidityLean.codeLens.verify'], [5, 'unknown (4 ms)', '']]);
  }
});

test('the job selection is read from the public verifySelection field, never from the cache key', () => {
  const gutter = require('../../../src/server-features/verification-gutter.cjs');
  const running = {verifyPromise: Promise.resolve(), verifyAbort: new AbortController()};
  // A cache key alone, in the layout the service used to be parsed for, selects nothing.
  const keyOnly = document({...running, verifyKey: JSON.stringify(['file:///w/C.sol', 'hash', 'fixed', '', false, 'C', 'g', false, false, false])});
  assert.equal(gutter.jobSelection(keyOnly), null);
  assert.deepEqual(gutter.activeSymbols(keyOnly), []);
  // The public field wins over a contradicting key.
  const both = document({...running, verifyKey: keyOnly.verifyKey, verifySelection: {listing: false, contract: 'C', function: 'f'}});
  assert.deepEqual(gutter.jobSelection(both), {listing: false, contract: 'C', function: 'f'});
  assert.deepEqual(gutter.activeSymbols(both).map(symbol => symbol.name), ['f']);
  assert.deepEqual(gutter.jobSelection(document({verifySelection: {listing: true, contract: '', function: ''}})), {listing: true, contract: undefined, function: undefined});
});

test('the projection without live state is unchanged', () => {
  assert.deepEqual(titles(lenses({results: [row(1, 'f', 'proved')]}, 'file:///a.sol', 7)), [[1, 'Verify', 'solidityLean.codeLens.verify'], [1, 'proved (4 ms)', '']]);
  assert.deepEqual(lenses(null, 'file:///a.sol', 7), []);
});

test('symbol lenses are served by the one client command pair, with the lens target as sent', async t => {
  const {host} = require('./client-host.cjs'), h = host(t);
  const feature = require('../../../src/features/verification-gutter-symbols.cjs').activate(h.context, h.services);
  t.after(() => feature.dispose());
  const open = h.document('/w/C.sol'); open.version = 3; h.show(open);
  const doc = document({uri: open.uri.toString()}), [verify] = forDocument(service(doc), {textDocument: {uri: doc.uri}});
  const cancel = forDocument(service(document({uri: doc.uri, verifyPromise: Promise.resolve(), verifyAbort: new AbortController(), verifySelection: {listing: false}})), {textDocument: {uri: doc.uri}})[0];
  for (const value of [verify, cancel]) assert.equal(await h.commands.get(value.command.command)(...value.command.arguments), true);
  assert.deepEqual(h.requests.map(request => [request.method, request.version, request.params]), [['dafny/textDocument/verifySymbol', 3, {position: {line: 1, character: 11}}], ['dafny/textDocument/cancelVerifySymbol', 3, {position: {line: 1, character: 11}}]]);
  open.version = 4;
  assert.equal(await h.commands.get(verify.command.command)(...verify.command.arguments), false, 'a lens of an older version sends nothing');
  h.vscode.workspace.isTrusted = undefined;
  assert.equal(await h.commands.get(verify.command.command)({...verify.command.arguments[0], version: 4}), false, 'untrusted or unknown trust sends nothing');
  assert.equal(h.requests.length, 2);
});
