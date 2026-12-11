// Verification gutter view over an injected VS Code boundary: the decoration
// contract and lifecycle are checked; no rendered pixels are claimed.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const view = require('../../../src/features/verification-gutter.cjs');
const {host} = require('./client-host.cjs');
const method = 'dafny/verification/status/gutter';

test('icon mapping covers every line status and unknown codes draw nothing', () => {
  assert.equal(view.method, method);
  assert.deepEqual([0, 1, 200, 201, 202, 300, 301, 302, 310, 321, 350, 400, 401, 402, 500, 203, 999, 600].map(view.iconFor),
    [null, 'scheduled', 'verified', 'verified-obsolete', 'verified-verifying', 'error-range', 'error-range-obsolete', 'error-range-verifying', 'error-range-start', 'error-range-end-obsolete', 'error-range', 'error', 'error-obsolete', 'error-verifying', 'resolution-error', null, null, null]);
  assert.deepEqual(view.addCosmetics([0, 300, 300, 300, 0, 400, 300, 0, 301]), [0, 310, 300, 320, 0, 400, 320, 0, 311]);
  assert.deepEqual([200, 202, 302, 400, 500, 1, 0].map(view.obsolete), [201, 201, 301, 401, 0, 1, 0]);
});

test('decoration types follow the original contract: whole line, closed range, gutter icon and ruler colour', t => {
  const h = host(t), feature = view.activate(h.context, h.services);
  t.after(() => feature.dispose());
  // 12 static + 5 animated icons with two frames, in normal and gray mode.
  assert.equal(h.created.length, 2 * (12 + 5 * 2));
  for (const type of h.created) {
    assert.equal(type.options.isWholeLine, true); assert.equal(type.options.rangeBehavior, 1);
    assert.ok(fs.statSync(type.options.gutterIconPath.fsPath).isFile());
    assert.match(fs.readFileSync(type.options.gutterIconPath.fsPath, 'utf8'), /^<svg /);
  }
  const colour = name => h.created.find(type => type.name === name).options.overviewRulerColor;
  assert.equal(colour('verified'), '#2e9e4f'); assert.equal(colour('error'), '#e5534b'); assert.equal(colour('error-range-start'), '#f0883e'); assert.equal(colour('scheduled'), '#9e9e9e');
  assert.equal(colour('gray-verified'), '#9e9e9e'); assert.equal(colour('gray-resolution-error'), '#e5534b');
  assert.equal(new Set(h.created.map(type => type.options.gutterIconPath.fsPath)).size, h.created.length, 'every state has its own icon');
  for (const name of ['close', 'active', 'visible', 'change', 'config']) assert.equal(h.events.get(name).size, 1, name);
  assert.equal(h.listeners.get(method).size, 1);
});

test('without writable storage the packaged state icons are used and nothing is written', t => {
  const h = host(t, {storage: false}), feature = view.activate(h.context, h.services);
  t.after(() => feature.dispose());
  assert.deepEqual([...new Set(h.created.map(type => type.name))].sort(), ['error', 'pending', 'proved', 'running']);
  assert.equal(view.materialize(undefined), null);
  assert.equal(view.materialize(path.join(os.devNull, 'not-a-directory')), null);
});

test('line statuses draw per icon; closed, foreign, stale and malformed notifications change nothing', t => {
  const h = host(t), feature = view.activate(h.context, h.services);
  t.after(() => feature.dispose());
  const doc = h.document('/w/C.sol'), other = h.document('/w/D.sol'), [editor, second] = h.show(doc, other), uri = doc.uri.toString();
  h.service.emit(method, {uri, version: 1, perLineStatus: [0, 200, 200, 0, 400, 300]});
  assert.deepEqual(editor.icons(), {verified: [1, 2], error: [4], 'error-range-end': [5]});
  assert.deepEqual(second.icons(), {});
  const before = JSON.stringify(editor.icons());
  for (const bad of [{uri, version: 1, sourceHash: 'previous synchronization', perLineStatus: [400]}, {uri, version: 2, perLineStatus: [500]}, {uri: 'file:///closed.sol', version: 1, perLineStatus: [200]}, {uri, version: 1, perLineStatus: 'x'}, {uri, version: 1, perLineStatus: [-1]}, {uri, version: 1, perLineStatus: [1.5]}, {uri: 7, perLineStatus: []}, null])
    h.service.emit(method, bad);
  assert.equal(JSON.stringify(editor.icons()), before);
  h.service.emit(method, {uri, version: 1, sourceHash: require('node:crypto').createHash('sha256').update(doc.getText()).digest('hex'), perLineStatus: [0, 200, 200, 0, 400, 300]});
  assert.equal(JSON.stringify(editor.icons()), before, 'a matching source hash is accepted');
  // Lines beyond the document are not drawn.
  h.service.emit(method, {uri, perLineStatus: [200, 0, 0, 0, 0, 0, 200, 200]});
  assert.deepEqual(editor.icons(), {verified: [0]});
});

test('verifying lines animate between two frames and the timer stops when nothing is verifying', t => {
  t.mock.timers.enable({apis: ['setInterval', 'setTimeout']});
  const h = host(t), feature = view.activate(h.context, h.services);
  t.after(() => feature.dispose());
  const doc = h.document('/w/C.sol'), [editor] = h.show(doc), uri = doc.uri.toString();
  h.service.emit(method, {uri, version: 1, perLineStatus: [202, 202, 0, 402]});
  assert.deepEqual(editor.icons(), {'verified-verifying-0': [0, 1], 'error-verifying-0': [3]});
  t.mock.timers.tick(view.frameMs);
  assert.deepEqual(editor.icons(), {'verified-verifying-1': [0, 1], 'error-verifying-1': [3]});
  t.mock.timers.tick(view.frameMs);
  assert.deepEqual(editor.icons(), {'verified-verifying-0': [0, 1], 'error-verifying-0': [3]});
  h.service.emit(method, {uri, version: 1, perLineStatus: [200, 200, 0, 400]});
  const settled = JSON.stringify(editor.icons());
  assert.deepEqual(editor.icons(), {verified: [0, 1], error: [3]});
  t.mock.timers.tick(view.frameMs * 5);
  assert.equal(JSON.stringify(editor.icons()), settled);
});

test('a resolution failure waits, then grays earlier statuses under the error lines; a newer result wins', t => {
  t.mock.timers.enable({apis: ['setInterval', 'setTimeout']});
  const h = host(t), feature = view.activate(h.context, h.services);
  t.after(() => feature.dispose());
  const doc = h.document('/w/C.sol'), [editor] = h.show(doc), uri = doc.uri.toString();
  h.service.emit(method, {uri, version: 1, perLineStatus: [200, 200, 400, 0]});
  h.service.emit(method, {uri, version: 1, perLineStatus: [0, 500, 0, 0]});
  assert.deepEqual(editor.icons(), {verified: [0, 1], error: [2]}, 'unchanged during the delay');
  t.mock.timers.tick(view.resolutionDelayMs);
  assert.deepEqual(editor.icons(), {'gray-verified-obsolete': [0], 'gray-resolution-error': [1], 'gray-error-obsolete': [2]});
  h.service.emit(method, {uri, version: 1, perLineStatus: [0, 500, 0, 0]});
  h.service.emit(method, {uri, version: 1, perLineStatus: [200, 200, 200, 0]});
  t.mock.timers.tick(view.resolutionDelayMs * 2);
  assert.deepEqual(editor.icons(), {verified: [0, 1, 2]}, 'the pending failure was superseded');
  // A failure for a version that is edited before the delay ends is dropped.
  h.service.emit(method, {uri, version: 1, perLineStatus: [500, 0, 0, 0]});
  doc.version = 2; t.mock.timers.tick(view.resolutionDelayMs);
  assert.deepEqual(editor.icons(), {verified: [0, 1, 2]});
});

test('edit, close, editor switches and the display setting redraw without losing other files', t => {
  const h = host(t), feature = view.activate(h.context, h.services);
  const a = h.document('/w/A.sol'), b = h.document('/w/B.sol'), [first, second] = h.show(a, b);
  h.service.emit(method, {uri: a.uri.toString(), version: 1, perLineStatus: [200, 400]});
  h.service.emit(method, {uri: b.uri.toString(), version: 1, perLineStatus: [0, 200]});
  // An edit makes the shown result obsolete at once; empty change events do not.
  h.fire('change', {document: a, contentChanges: []});
  assert.deepEqual(first.icons(), {verified: [0], error: [1]});
  a.version = 2; h.fire('change', {document: a, contentChanges: [{}]});
  assert.deepEqual(first.icons(), {'verified-obsolete': [0], 'error-obsolete': [1]});
  assert.deepEqual(second.icons(), {verified: [1]});
  // The setting hides and restores every editor without new notifications.
  h.config.displayGutterStatus = false; h.fire('config', {affectsConfiguration: key => key === 'solidityLean.displayGutterStatus'});
  assert.deepEqual([first.icons(), second.icons()], [{}, {}]);
  h.config.displayGutterStatus = true; h.fire('config', {affectsConfiguration: () => false});
  assert.deepEqual(second.icons(), {});
  h.fire('config', {affectsConfiguration: key => key === 'solidityLean.displayGutterStatus'});
  assert.deepEqual(second.icons(), {verified: [1]});
  // A newly active editor for the same document receives the current state.
  const again = h.editor(b); h.vscode.window.visibleTextEditors = [first, second, again]; h.vscode.window.activeTextEditor = again; h.fire('active', again);
  assert.deepEqual(again.icons(), {verified: [1]});
  // Closing discards the file; a late notification cannot revive it.
  a.isClosed = true; h.vscode.workspace.textDocuments = [b]; h.fire('close', a);
  assert.deepEqual(first.icons(), {});
  h.service.emit(method, {uri: a.uri.toString(), version: 2, perLineStatus: [200, 200]});
  assert.deepEqual(first.icons(), {});
  assert.deepEqual(second.icons(), {verified: [1]});
  feature.dispose();
  h.service.emit(method, {uri: b.uri.toString(), version: 1, perLineStatus: [400, 400]});
  assert.deepEqual(second.icons(), {verified: [1]}, 'a disposed view ignores notifications');
  for (const name of ['close', 'active', 'visible', 'change', 'config']) assert.equal(h.events.get(name).size, 0, name);
});

test('the feature registry owns the listener and every decoration type', async t => {
  const h = host(t), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'gutter-feature-'));
  t.after(() => fs.rmSync(dir, {recursive: true, force: true}));
  fs.writeFileSync(path.join(dir, 'verification-gutter.cjs'), `module.exports=require(${JSON.stringify(require.resolve('../../../src/features/verification-gutter.cjs'))});`);
  const registry = require('../../../src/features/index.cjs').create(h.context, {vscode: h.vscode, service: h.service, client: h.service, output: h.services.output, contributed: []}, dir);
  await registry.start({});
  assert.deepEqual(h.output, []);
  assert.equal(h.listeners.get(method).size, 1); assert.equal(h.created.length, 44);
  await registry.dispose();
  assert.equal(h.listeners.get(method).size, 0);
  assert.ok(h.created.every(type => type.disposed));
});

test('a host without server notifications activates idle instead of failing', t => {
  const h = host(t);
  const feature = view.activate(h.context, {vscode: h.vscode, output: h.services.output, service: {}, onNotification() {throw new Error('Server notifications are unavailable');}});
  assert.match(h.output.join('\n'), /idle/);
  feature.dispose();
});
