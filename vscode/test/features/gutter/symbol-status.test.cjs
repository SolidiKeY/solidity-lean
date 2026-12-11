// Client side of the Dafny verification protocol over an injected boundary.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const symbols = require('../../../src/features/verification-gutter-symbols.cjs');
const {host} = require('./client-host.cjs');
const M = symbols.methods, S = symbols.PublishedVerificationStatus;
const range = (line, from, to) => ({start: {line, character: from}, end: {line, character: to}});

test('the client subscribes to the original notification methods and sends the original requests', async t => {
  const h = host(t), feature = symbols.activate(h.context, h.services);
  t.after(() => feature.dispose());
  assert.deepEqual([...h.listeners.keys()].sort(), ['dafny/compilation/status', 'dafny/textDocument/symbolStatus', 'dafny/verification/completed', 'dafny/verification/started', 'dafnyLanguageServerVersionReceived']);
  assert.deepEqual([...h.commands.keys()].sort(), ['solidityLean.cancelVerifySymbol', 'solidityLean.symbolStatus', 'solidityLean.verifySymbol']);
  const doc = h.document('/w/C.sol'), [editor] = h.show(doc), uri = doc.uri.toString();
  editor.selection.active = {line: 3, character: 4};
  assert.equal(await h.commands.get('solidityLean.verifySymbol')(), true);
  assert.equal(await h.commands.get('solidityLean.cancelVerifySymbol')({uri, version: 1, position: {line: 1, character: 2, extra: 'dropped'}}), true);
  assert.deepEqual(h.requests, [
    {method: 'dafny/textDocument/verifySymbol', uri, version: 1, params: {position: {line: 3, character: 4}}},
    {method: 'dafny/textDocument/cancelVerifySymbol', uri, version: 1, params: {position: {line: 1, character: 2}}}]);
  h.service.reply = false;
  assert.equal(await h.commands.get('solidityLean.verifySymbol')(), false, 'the server found no verifiable there');
});

test('requests need trust, an open current document and a valid position; failures are reported once', async t => {
  const h = host(t), feature = symbols.activate(h.context, h.services);
  t.after(() => feature.dispose());
  const doc = h.document('/w/C.sol'), uri = doc.uri.toString(), verify = h.commands.get('solidityLean.verifySymbol');
  assert.equal(await verify(), false, 'no active editor');
  h.show(doc);
  for (const bad of [{uri, position: {line: -1, character: 0}}, {uri: 'file:///closed.sol', position: {line: 0, character: 0}}, {uri, version: 2, position: {line: 0, character: 0}}, {position: {line: 0, character: 0}}, 'x'])
    assert.equal(await verify(bad), false);
  h.vscode.workspace.isTrusted = false;
  assert.equal(await verify(), false);
  assert.deepEqual(h.requests, []);
  h.vscode.workspace.isTrusted = true;
  h.service.reply = Object.assign(new Error('Document content changed'), {code: -32801});
  assert.equal(await verify(), false); assert.deepEqual(h.output, [], 'a superseded request is quiet');
  h.service.reply = new Error('boom');
  assert.equal(await verify(), false);
  assert.deepEqual(h.output, ['dafny/textDocument/verifySymbol failed: boom', 'error: Solidity Lean: boom']);
});

test('reported state is recorded per open document version and never from closed, stale or malformed packets', async t => {
  const h = host(t), feature = symbols.activate(h.context, h.services);
  const a = h.document('/w/A.sol'), b = h.document('/w/B.sol'), ua = a.uri.toString(), ub = b.uri.toString(), read = h.commands.get('solidityLean.symbolStatus');
  h.show(a, b);
  assert.equal(read(ua), null);
  h.service.emit(M.version, '1.2.3');
  h.service.emit(M.compilation, {uri: ua, version: 1, status: 'ResolutionSucceeded', message: null});
  h.service.emit(M.symbolStatus, {uri: ua, version: 1, namedVerifiables: [{nameRange: range(1, 11, 12), status: S.Running, extra: 1}, {nameRange: range(5, 11, 12), status: S.Stale}]});
  h.service.emit(M.started, {uri: ua, version: 1});
  assert.deepEqual(read(ua), {version: 1, namedVerifiables: [{nameRange: range(1, 11, 12), status: 2}, {nameRange: range(5, 11, 12), status: 0}], compilation: {status: 'ResolutionSucceeded', message: null}, verifying: true, verified: null, serverVersion: '1.2.3'});
  assert.deepEqual(read(), read(ua), 'defaults to the active editor');
  const before = JSON.stringify(read(ua));
  for (const [name, bad] of [[M.symbolStatus, {uri: ua, version: 1, sourceHash: 'previous synchronization', namedVerifiables: []}], [M.symbolStatus, {uri: ua, version: 2, namedVerifiables: []}], [M.symbolStatus, {uri: ua, version: 1, namedVerifiables: [{nameRange: range(0, 0, 1), status: 3}]}], [M.symbolStatus, {uri: ua, version: 1, namedVerifiables: [{status: 5}]}],
    [M.symbolStatus, {uri: 'file:///closed.sol', version: 1, namedVerifiables: []}], [M.completed, {uri: ua, version: 1, verified: 'yes'}], [M.completed, {uri: ua, version: 0, verified: true}], [M.compilation, {uri: ua, version: 1, status: 'Invented'}], [M.started, null], [M.version, 7]])
    h.service.emit(name, bad);
  assert.equal(JSON.stringify(read(ua)), before);
  assert.equal(read('file:///closed.sol'), null); assert.equal(read(ub), null);
  h.service.emit(M.completed, {uri: ua, version: 1, verified: false});
  assert.deepEqual([read(ua).verifying, read(ua).verified], [false, false]);
  assert.deepEqual(h.output, [`Verification completed for ${ua}: not verified`]);
  h.service.emit(M.symbolStatus, {uri: ub, version: 1, namedVerifiables: [{nameRange: range(0, 0, 1), status: S.Correct}]});
  // An edit and a close discard only that document.
  a.version = 2; h.fire('change', {document: a, contentChanges: [{}]});
  assert.equal(read(ua), null); assert.equal(read(ub).namedVerifiables[0].status, S.Correct);
  b.isClosed = true; h.vscode.workspace.textDocuments = [a]; h.fire('close', b);
  assert.equal(read(ub), null);
  h.service.emit(M.symbolStatus, {uri: ub, version: 1, namedVerifiables: []});
  assert.equal(read(ub), null, 'a late notification cannot revive a closed file');
  feature.dispose();
  h.service.emit(M.symbolStatus, {uri: ua, version: 2, namedVerifiables: []});
  assert.equal(read(ua), null);
  assert.equal(await h.commands.get('solidityLean.verifySymbol')({uri: ua, position: {line: 0, character: 0}}), false, 'a disposed feature sends nothing');
});

test('a host without server notifications activates idle instead of failing', t => {
  const h = host(t);
  const feature = symbols.activate(h.context, {...h.services, service: {}, onNotification() {throw new Error('Server notifications are unavailable');}});
  assert.match(h.output.join('\n'), /idle/);
  feature.dispose();
});
