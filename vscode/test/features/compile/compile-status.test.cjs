'use strict';
// Compilation status: the server feature emits dafny/compilation/status from
// the core document phases; the client feature shows the active document's
// status in a left status-bar item. Compiler calls are injected (no solc).
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {pathToFileURL} = require('node:url');
const {SolidityService} = require('../../../src/lsp-server.cjs');
const serverFeature = require('../../../src/server-features/compile-status.cjs');
const serverRegistry = require('../../../src/server-features/index.cjs');
const clientFeature = require('../../../src/features/compile-status.cjs');
const clientRegistry = require('../../../src/features/index.cjs');

const hash = text => createHash('sha256').update(text).digest('hex');
const method = 'dafny/compilation/status';

function shim(t, target) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'compile-status-feature-'));
  t.after(() => fs.rmSync(dir, {recursive: true, force: true}));
  fs.writeFileSync(path.join(dir, 'compile-status.cjs'), `module.exports=require(${JSON.stringify(target)});`);
  return dir;
}
function peer(events) {
  return {closed: false, requests: new Map(), notifications: new Map(),
    notify(name, params) {events.push({method: name, params: structuredClone(params)});},
    onRequest(name, handler) {this.requests.set(name, handler);},
    onNotification(name, handler) {this.notifications.set(name, handler); return {dispose: () => this.notifications.delete(name)};}};
}
const compiled = text => ({fixture: {header: {sourceSha256: hash(text)}, ast: {nodes: []}}, rawAst: {nodeType: 'SourceUnit', nodes: []}, diagnostics: [], text: '{}', hash: '0x0'});

test('compilation status mapping follows Dafny CompilationStatus names', () => {
  assert.deepEqual(serverFeature.compilationStatus('compiling'), {status: 'Parsing'});
  assert.deepEqual(serverFeature.compilationStatus('ready'), {status: 'ResolutionSucceeded'});
  assert.deepEqual(serverFeature.compilationStatus('queued'), {status: 'PreparingVerification'});
  assert.deepEqual(serverFeature.compilationStatus('error', {phase: 'compilation', message: 'ParserError: Expected identifier'}), {status: 'ParsingFailed', message: 'ParserError: Expected identifier'});
  assert.deepEqual(serverFeature.compilationStatus('error', {phase: 'compilation', message: 'DeclarationError: Undeclared identifier.'}), {status: 'ResolutionFailed', message: 'DeclarationError: Undeclared identifier.'});
  for (const [state, extra] of [['cancelled'], ['running'], ['complete'], ['error', {phase: 'verification', message: 'x'}]]) assert.equal(serverFeature.compilationStatus(state, extra), null, state);
});

test('a real document service emits dafny/compilation/status after each core status, per version', async t => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'compile-status-service-')), events = [], p = peer(events);
  let fail = false;
  const service = new SolidityService(p, root, {automaticVerification: 'never'}, {fingerprint: () => 'fixed', analyze: async doc => {
    if (fail) throw Object.assign(new Error('ParserError: Expected pragma, import directive or contract/interface/library/struct/enum/constant/function/error definition.'), {diagnostics: []});
    return compiled(doc.text);
  }});
  const registry = await serverRegistry.register(p, service, shim(t, require.resolve('../../../src/server-features/compile-status.cjs')));
  t.after(async () => {await registry.dispose(); await service.dispose(); fs.rmSync(root, {recursive: true, force: true});});
  assert.ok(!events.some(e => e.method === 'window/logMessage'), JSON.stringify(events));
  const uri = pathToFileURL(path.join(root, 'C.sol')).href;
  const doc = service.open({uri, version: 1, text: 'contract C {}'});
  clearTimeout(doc.timer);
  await service.analyze(doc);
  const statuses = () => events.filter(e => e.method === method).map(e => e.params);
  assert.deepEqual(statuses(), [{uri, version: 1, status: 'Parsing'}, {uri, version: 1, status: 'ResolutionSucceeded'}]);
  // The core packet is unchanged and precedes the Dafny packet.
  const order = events.filter(e => e.method === method || e.method === 'solidityLean/status').map(e => e.method === method ? e.params.status : e.params.state);
  assert.deepEqual(order.slice(-4), ['compiling', 'Parsing', 'ready', 'ResolutionSucceeded']);
  fail = true;
  service.change({textDocument: {uri, version: 2}, contentChanges: [{text: 'contract C {'}]});
  clearTimeout(doc.timer);
  await assert.rejects(service.analyze(doc), /ParserError/);
  assert.deepEqual(statuses().slice(2).map(s => [s.version, s.status]), [[2, 'Parsing'], [2, 'ParsingFailed']]);
  assert.match(statuses().at(-1).message, /ParserError/);
  // Disposal restores the core method; later phases emit nothing Dafny-shaped.
  await registry.dispose();
  assert.equal(Object.hasOwn(service, 'status'), false);
  fail = false;
  service.change({textDocument: {uri, version: 3}, contentChanges: [{text: 'contract C {}'}]});
  clearTimeout(doc.timer);
  await service.analyze(doc);
  assert.equal(statuses().length, 4);
  assert.ok(events.some(e => e.method === 'solidityLean/status' && e.params.version === 3 && e.params.state === 'ready'));
});

test('verification phases and a recompile that keeps a report close every spinner with ResolutionSucceeded', async t => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'compile-status-close-')), events = [], p = peer(events);
  const service = new SolidityService(p, root, {automaticVerification: 'never'}, {fingerprint: () => 'fixed', analyze: async doc => compiled(doc.text)});
  const registry = await serverRegistry.register(p, service, shim(t, require.resolve('../../../src/server-features/compile-status.cjs')));
  t.after(async () => {await registry.dispose(); await service.dispose(); fs.rmSync(root, {recursive: true, force: true});});
  const uri = pathToFileURL(path.join(root, 'C.sol')).href, doc = service.open({uri, version: 1, text: 'contract C {}'});
  clearTimeout(doc.timer);
  await service.analyze(doc);
  const statuses = () => events.filter(e => e.method === method).map(e => e.params.status);
  for (const [state, extra] of [['queued'], ['running'], ['complete'], ['queued'], ['error', {phase: 'verification', message: 'x'}], ['queued'], ['cancelled']]) service.status(doc, state, extra);
  assert.deepEqual(statuses(), ['Parsing', 'ResolutionSucceeded', 'PreparingVerification', 'ResolutionSucceeded', 'PreparingVerification', 'ResolutionSucceeded', 'PreparingVerification', 'ResolutionSucceeded']);
  // A recompile that keeps an earlier report gets no core ready status.
  doc.report = {results: []}; doc.compiled = null; doc.index = null;
  await service.analyze(doc);
  assert.deepEqual(statuses().slice(-2), ['Parsing', 'ResolutionSucceeded']);
  assert.equal(events.filter(e => e.method === 'solidityLean/status').at(-1).params.state, 'compiling');
});

function host() {
  const listeners = {}, items = [], docs = [], commands = new Map(), output = [];
  const on = name => fn => {(listeners[name] ||= new Set()).add(fn); return {dispose: () => listeners[name].delete(fn)};};
  const vscode = {
    StatusBarAlignment: {Left: 1, Right: 2},
    commands: {registerCommand(name, fn) {commands.set(name, fn); return {dispose: () => commands.delete(name)};}},
    window: {activeTextEditor: undefined, showInformationMessage() {}, onDidChangeActiveTextEditor: on('active'),
      createStatusBarItem(alignment, priority) {const item = {alignment, priority, text: '', tooltip: '', visible: false, disposed: false, show() {this.visible = true;}, hide() {this.visible = false;}, dispose() {this.disposed = true; this.visible = false;}}; items.push(item); return item;}},
    workspace: {textDocuments: docs, onDidCloseTextDocument: on('close'), onDidChangeTextDocument: on('change')}
  };
  const doc = name => {const d = {uri: {scheme: 'file', fsPath: `/w/${name}`, toString() {return `file:///w/${name}`;}}, languageId: 'solidity', version: 1, isClosed: false}; docs.push(d); return d;};
  const fire = (name, value) => {for (const fn of [...(listeners[name] || [])]) fn(value);};
  const notifications = new Map();
  const service = {onNotification(name, fn) {(notifications.get(name) || notifications.set(name, new Set()).get(name)).add(fn); return {dispose: () => notifications.get(name).delete(fn)};},
    emit(name, params) {for (const fn of [...(notifications.get(name) || [])]) fn(params);}};
  return {vscode, items, doc, fire, service, notifications, listeners, commands, output: {appendLine: line => output.push(line)}, lines: output};
}

test('status bar shows the active document compilation status and ignores stale, foreign and closed packets', async t => {
  const h = host();
  const registry = clientRegistry.create({subscriptions: []}, {vscode: h.vscode, output: h.output, service: h.service, contributed: [], coreCommands: []}, shim(t, require.resolve('../../../src/features/compile-status.cjs')));
  await registry.start({});
  assert.deepEqual(h.lines, []);
  assert.equal(h.items.length, 1);
  const item = h.items[0];
  assert.equal(item.alignment, h.vscode.StatusBarAlignment.Left);
  assert.equal(item.command, 'solidityLean.openStatusBarMenu');
  assert.equal(item.visible, false);
  const a = h.doc('A.sol'), b = h.doc('B.sol');
  h.vscode.window.activeTextEditor = {document: a};
  h.service.emit(method, {uri: a.uri.toString(), version: 1, status: 'Parsing'});
  assert.equal(item.visible, true); assert.equal(item.text, '$(sync~spin) Parsing...');
  h.service.emit(method, {uri: a.uri.toString(), version: 1, status: 'ResolutionSucceeded'});
  assert.equal(item.text, '$(book) Resolved (not verified)');
  // Another document's packet does not change the shown status.
  h.service.emit(method, {uri: b.uri.toString(), version: 1, status: 'ResolutionFailed', message: 'DeclarationError'});
  assert.equal(item.text, '$(book) Resolved (not verified)');
  // Switching the active editor shows that document's own status.
  h.vscode.window.activeTextEditor = {document: b}; h.fire('active', {document: b});
  assert.equal(item.text, '$(error) Resolution Failed'); assert.match(item.tooltip, /DeclarationError/);
  // Stale versions cannot overwrite: the client is at version 2.
  a.version = 2; h.fire('change', {document: a, contentChanges: [{}]});
  h.service.emit(method, {uri: a.uri.toString(), version: 1, status: 'ParsingFailed'});
  h.vscode.window.activeTextEditor = {document: a}; h.fire('active', {document: a});
  assert.equal(item.text, '$(book) Resolved (not verified)');
  h.service.emit(method, {uri: a.uri.toString(), version: 2, status: 'ParsingFailed', message: 'ParserError'});
  assert.equal(item.text, '$(error) Parsing Failed');
  // A core cancelled status drops a Parsing entry that has no compilation.
  h.service.emit(method, {uri: a.uri.toString(), version: 2, status: 'Parsing'});
  assert.equal(item.text, '$(sync~spin) Parsing...');
  h.service.emit('solidityLean/status', {uri: a.uri.toString(), version: 1, state: 'cancelled'});
  assert.equal(item.visible, true, 'an older cancellation cannot drop the current status');
  h.service.emit('solidityLean/status', {uri: a.uri.toString(), version: 2, state: 'cancelled'});
  assert.equal(item.visible, false);
  h.service.emit(method, {uri: a.uri.toString(), version: 2, status: 'ParsingFailed', message: 'ParserError'});
  assert.equal(item.text, '$(error) Parsing Failed');
  // Closing drops the status; a late packet cannot revive it.
  a.isClosed = true; h.fire('close', a);
  assert.equal(item.visible, false);
  h.service.emit(method, {uri: a.uri.toString(), version: 2, status: 'Parsing'});
  assert.equal(item.visible, false);
  // Non-Solidity editors hide the item; malformed packets are ignored and logged.
  const text = {uri: {scheme: 'file', fsPath: '/w/notes.txt', toString: () => 'file:///w/notes.txt'}, languageId: 'plaintext', version: 1, isClosed: false};
  h.vscode.window.activeTextEditor = {document: text}; h.fire('active', {document: text});
  assert.equal(item.visible, false);
  h.service.emit(method, {uri: b.uri.toString(), version: 1, status: 'Verified'});
  assert.equal(h.lines.length, 1);
  await registry.dispose();
  assert.equal(item.disposed, true);
  assert.equal(h.notifications.get(method).size, 0);
  assert.equal(h.notifications.get('solidityLean/status').size, 0);
  for (const name of ['active', 'close', 'change']) assert.equal(h.listeners[name].size, 0, name);
});

test('every Dafny compilation status name has status-bar text', () => {
  for (const name of ['Parsing', 'Resolving', 'ParsingFailed', 'ResolutionFailed', 'ResolutionSucceeded', 'CompilationSucceeded', 'PreparingVerification']) assert.equal(typeof clientFeature.texts[name], 'string', name);
  assert.equal(clientFeature.command, 'solidityLean.openStatusBarMenu');
  const manifest = JSON.parse(fs.readFileSync(path.join(__dirname, '../../../package.json'), 'utf8'));
  assert.ok(manifest.contributes.commands.some(entry => entry.command === clientFeature.command));
});
