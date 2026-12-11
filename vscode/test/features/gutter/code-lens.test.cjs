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
  assert.deepEqual(titles(values), [[1, 'Verify', 'solidityLean.codeLens.verifySymbol'], [5, 'Verify', 'solidityLean.codeLens.verifySymbol']]);
  assert.deepEqual(values[0].command.arguments, [{uri: doc.uri, version: 3, position: {line: 1, character: 11}}]);
  assert.deepEqual(forDocument(service(doc), {textDocument: {uri: doc.uri, version: 2}}), [], 'a stale version gets nothing');
  assert.deepEqual(forDocument(service(document({index: null})), {textDocument: {uri: doc.uri}}), [], 'no analysis is started for lenses');
});

test('a running job replaces Verify by Cancel only on the declarations it covers', () => {
  const key = selection => JSON.stringify(['file:///w/C.sol', 'hash', 'fixed', '', false, selection.contract || '', selection.function || '', false, false, false]);
  const job = selection => ({verifyPromise: Promise.resolve(), verifyAbort: new AbortController(), verifyKey: key(selection)});
  const one = document(job({contract: 'C', function: 'g'}));
  assert.deepEqual(titles(forDocument(service(one), {textDocument: {uri: one.uri}})), [[1, 'Verify', 'solidityLean.codeLens.verifySymbol'], [5, 'Cancel', 'solidityLean.codeLens.cancelSymbol'], [5, 'verification in progress', '']]);
  const all = document({...job({}), report: {results: [row(1, 'f', 'proved'), row(5, 'g', 'error')], errors: []}});
  const values = forDocument(service(all), {textDocument: {uri: all.uri}});
  assert.deepEqual(titles(values), [[1, 'Cancel', 'solidityLean.codeLens.cancelSymbol'], [1, 'verification in progress', ''], [5, 'Cancel', 'solidityLean.codeLens.cancelSymbol'], [5, 'verification in progress', '']]);
  assert.deepEqual(values[2].command.arguments, [{uri: all.uri, version: 3, position: {line: 5, character: 11}}]);
  // A finished or aborted job, and a listing, leave the retained rows as they were.
  const aborted = job({}); aborted.verifyAbort.abort();
  for (const idle of [{verifyPromise: null, verifyAbort: new AbortController(), verifyKey: key({})}, aborted, {...job({}), verifyKey: JSON.stringify(['u', 'h', 'g', '', true, '', '', false, false, false])}]) {
    const doc = document({...idle, report: all.report});
    assert.deepEqual(titles(forDocument(service(doc), {textDocument: {uri: doc.uri}})), [[1, 'Verify', 'solidityLean.codeLens.verify'], [1, 'proved (4 ms)', ''], [5, 'Verify', 'solidityLean.codeLens.verify'], [5, 'unknown (4 ms)', '']]);
  }
});

test('the projection without live state is unchanged', () => {
  assert.deepEqual(titles(lenses({results: [row(1, 'f', 'proved')]}, 'file:///a.sol', 7)), [[1, 'Verify', 'solidityLean.codeLens.verify'], [1, 'proved (4 ms)', '']]);
  assert.deepEqual(lenses(null, 'file:///a.sol', 7), []);
});

test('symbol lens commands send the original requests for the current trusted document only', async () => {
  const commands = new Map(), requests = [], output = [];
  const doc = {uri: {toString: () => 'file:///w/C.sol'}, version: 3, isClosed: false, getText: () => 'contract C {}'};
  const vscode = {extensions: {getExtension: () => undefined}, commands: {registerCommand(name, fn) {commands.set(name, fn); return {dispose() {commands.delete(name);}};}},
    window: {showErrorMessage: message => output.push(message)}, workspace: {isTrusted: true, textDocuments: [doc]}};
  const service = {reply: true, async request(method, document, params) {requests.push([method, document.version, params]); if (service.reply instanceof Error) throw service.reply; return service.reply;}};
  const context = {subscriptions: []};
  require('../../../src/features/code-lens.cjs').activate(context, {vscode, output: {appendLine: line => output.push(line)}, service});
  const target = {uri: 'file:///w/C.sol', version: 3, position: {line: 5, character: 11}};
  assert.equal(await commands.get('solidityLean.codeLens.verifySymbol')(target), true);
  assert.equal(await commands.get('solidityLean.codeLens.cancelSymbol')(target), true);
  assert.deepEqual(requests, [['dafny/textDocument/verifySymbol', 3, {position: {line: 5, character: 11}}], ['dafny/textDocument/cancelVerifySymbol', 3, {position: {line: 5, character: 11}}]]);
  for (const bad of [{...target, version: 2}, {...target, uri: 'file:///other.sol'}, {...target, position: {line: -1, character: 0}}, null])
    assert.equal(await commands.get('solidityLean.codeLens.verifySymbol')(bad), false);
  vscode.workspace.isTrusted = false;
  assert.equal(await commands.get('solidityLean.codeLens.cancelSymbol')(target), false);
  assert.equal(requests.length, 2);
  vscode.workspace.isTrusted = true; service.reply = Object.assign(new Error('changed'), {code: -32801});
  assert.equal(await commands.get('solidityLean.codeLens.verifySymbol')(target), false); assert.deepEqual(output, []);
  service.reply = new Error('boom');
  assert.equal(await commands.get('solidityLean.codeLens.verifySymbol')(target), false);
  assert.deepEqual(output, ['Verification failed: boom', 'Solidity Lean: boom']);
  for (const subscription of context.subscriptions) subscription.dispose();
  assert.equal(commands.size, 0);
});
