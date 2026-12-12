// Server crash recovery and the status-bar restart action (features/status-bar-recovery.cjs).
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {EventEmitter} = require('node:events');
const {pathToFileURL} = require('node:url');
const recovery = require('../../../src/features/status-bar-recovery.cjs');
const {LanguageServers} = require('../../../src/lsp-client.cjs');

function harness({selection = 'Restart server', open} = {}) {
  const events = [], items = [], logs = [], documents = [];
  const service = Object.assign(new EventEmitter(), {open: open || (doc => {events.push('open ' + doc.uri.toString()); return Promise.resolve({});})});
  const vscode = {
    StatusBarAlignment: {Left: 1, Right: 2},
    workspace: {textDocuments: documents},
    window: {showErrorMessage: (...args) => {events.push(['error', ...args]); return Promise.resolve(selection);}},
    commands: {executeCommand: name => {events.push('run ' + name);}}
  };
  const createStatusBarItem = (...args) => {const item = {args, visible: false, show() {this.visible = true;}, hide() {this.visible = false;}, dispose() {this.disposed = true;}}; items.push(item); return item;};
  let time = 0;
  const services = {vscode, service, createStatusBarItem, output: {appendLine: line => logs.push(line)}, now: () => time};
  return {events, items, logs, documents, service, services, advance: ms => {time += ms;}};
}
const doc = name => ({uri: {toString: () => 'file:///' + name}, isClosed: false});
const crash = (h, uris) => h.service.emit('serverError', Object.assign(new Error('Solidity language server exited null: '), {uris}));
const settle = () => new Promise(resolve => setImmediate(resolve));

test('a crashed server is restarted for the open documents it owned', async () => {
  const h = harness(), a = doc('a.sol'), b = doc('b.sol'), closed = Object.assign(doc('c.sol'), {isClosed: true});
  h.documents.push(a, b, closed);
  const feature = recovery.activate({}, h.services);
  crash(h, ['file:///a.sol', 'file:///c.sol']);
  await settle();
  assert.deepEqual(h.events, ['open file:///a.sol']);
  assert.match(h.logs[0], /stopped unexpectedly; restarting it for 1 open document\(s\) \(1 of 4/);
  assert.equal(feature.halted, false);
  assert.equal(h.items.length, 0);
  feature.dispose();
});

test('startup failures, cancellations and ownerless errors are not crashes', async () => {
  const h = harness(); h.documents.push(doc('a.sol'));
  const feature = recovery.activate({}, h.services);
  for (const code of ['STARTUP', 'CANCELLED']) h.service.emit('serverError', Object.assign(new Error(code), {code, uris: ['file:///a.sol']}));
  h.service.emit('serverError', Object.assign(new Error('no owner'), {uris: []}));
  h.service.emit('serverError', new Error('no uris'));
  await settle();
  assert.deepEqual(h.events, []);
  assert.equal(feature.crashes, 0);
  feature.dispose();
});

test('the fifth crash within 3 minutes halts restarts and offers a status-bar and message restart action', async () => {
  const h = harness(); h.documents.push(doc('a.sol'));
  const feature = recovery.activate({}, h.services);
  for (let n = 0; n < recovery.crashLimit; n++) {crash(h, ['file:///a.sol']); h.advance(1000);}
  await settle();
  assert.equal(h.events.filter(event => event === 'open file:///a.sol').length, recovery.crashLimit - 1);
  assert.equal(feature.halted, true);
  assert.equal(h.items.length, 1);
  const [item] = h.items;
  assert.equal(item.visible, true);
  assert.equal(item.command, 'solidityLean.restartServer');
  assert.match(item.text, /Solidity Lean stopped/);
  assert.deepEqual(h.events.find(Array.isArray), ['error', 'The Solidity Lean language server crashed 5 times in the last 3 minutes. It will not be restarted automatically.', 'Restart server']);
  assert.ok(h.events.includes('run solidityLean.restartServer'));
  // While halted, further crashes reopen nothing.
  crash(h, ['file:///a.sol']); await settle();
  assert.equal(h.events.filter(event => event === 'open file:///a.sol').length, recovery.crashLimit - 1);
  // A server started by the user ends the halt and resets the window.
  h.service.emit('identity', {serverInfo: {name: 'x', version: '1.0.0'}, uris: ['file:///a.sol']});
  assert.equal(item.visible, false);
  assert.equal(feature.halted, false);
  assert.equal(feature.crashes, 0);
  crash(h, ['file:///a.sol']); await settle();
  assert.equal(h.events.filter(event => event === 'open file:///a.sol').length, recovery.crashLimit);
  assert.equal(h.items.length, 1, 'the status-bar item is reused');
  feature.dispose();
});

test('crashes older than the 3 minute window do not count towards the limit', async () => {
  const h = harness(); h.documents.push(doc('a.sol'));
  const feature = recovery.activate({}, h.services);
  for (let n = 0; n < 2 * recovery.crashLimit; n++) {crash(h, ['file:///a.sol']); h.advance(recovery.windowMs / 3);}
  await settle();
  assert.equal(feature.halted, false);
  assert.equal(h.events.filter(event => event === 'open file:///a.sol').length, 2 * recovery.crashLimit);
  feature.dispose();
});

test('disposal releases the listeners and suppresses a pending restart action', async () => {
  let answer; const h = harness({selection: new Promise(resolve => {answer = resolve;})}); h.documents.push(doc('a.sol'));
  const feature = recovery.activate({}, h.services);
  for (let n = 0; n < recovery.crashLimit; n++) crash(h, ['file:///a.sol']);
  feature.dispose();
  answer('Restart server'); await settle();
  assert.ok(!h.events.includes('run solidityLean.restartServer'));
  assert.equal(h.service.listenerCount('serverError'), 0);
  assert.equal(h.service.listenerCount('identity'), 0);
  crash(h, ['file:///a.sol']); await settle();
  assert.equal(h.events.filter(event => event === 'open file:///a.sol').length, 0, 'disposal also drops restarts not yet started');
});

test('crash windows and halts are kept per server configuration', async () => {
  const h = harness(), a = doc('a/x.sol'), b = doc('b/y.sol'); h.documents.push(a, b);
  h.service.configuration = document => ({folder: document.uri.toString().split('/')[3]});
  const feature = recovery.activate({}, h.services);
  for (let n = 0; n < recovery.crashLimit - 1; n++) {crash(h, ['file:///a/x.sol']); crash(h, ['file:///b/y.sol']);}
  assert.equal(feature.halted, false, 'crashes in two folders do not add up');
  crash(h, ['file:///a/x.sol']);
  assert.equal(feature.halted, true);
  // A healthy server elsewhere does not end the halt of the crashed one.
  h.service.emit('identity', {uris: ['file:///b/y.sol']});
  assert.equal(feature.halted, true);
  assert.equal(h.items[0].visible, true);
  crash(h, ['file:///b/y.sol']); await settle();
  assert.equal(h.events.filter(event => event === 'open file:///b/y.sol').length, recovery.crashLimit - 1, 'b reached its own limit');
  assert.equal(h.events.filter(event => Array.isArray(event)).length, 2);
  h.service.emit('identity', {uris: ['file:///a/x.sol']});
  assert.equal(h.items[0].visible, true, 'b is still halted');
  h.service.emit('identity', {uris: ['file:///b/y.sol']});
  assert.equal(h.items[0].visible, false);
  assert.equal(feature.crashes, 0);
  feature.dispose();
});

test('a killed native server is replaced by a fresh server for its open document', async t => {
  const root = path.resolve(__dirname, '../../../..');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'solidity-crash-'));
  const file = path.join(dir, 'a.sol'); fs.writeFileSync(file, 'contract C {}');
  const document = {uri: pathToFileURL(file), version: 1, isClosed: false, languageId: 'solidity', getText: () => 'contract C {}'};
  const servers = new LanguageServers(() => ({backendPath: root, nodePath: process.execPath, projectRoot: dir, workers: 1, automaticVerification: 'never'}));
  t.after(async () => {await servers.dispose(); fs.rmSync(dir, {recursive: true, force: true});});
  const logs = [], errors = [];
  servers.on('serverError', error => errors.push(error));
  const feature = recovery.activate({}, {vscode: {workspace: {textDocuments: [document]}, window: {}, commands: {}}, service: servers, createStatusBarItem: () => assert.fail('no status item before the limit'), output: {appendLine: line => logs.push(line)}});
  t.after(() => feature.dispose());
  const first = await servers.open(document), pid = first.child.pid;
  const replaced = new Promise(resolve => servers.on('identity', identity => {const owner = servers.owners.get(document.uri.toString()); if (owner && owner !== first && identity.uris.includes(document.uri.toString())) resolve(owner);}));
  process.kill(pid, 'SIGKILL');
  const second = await replaced;
  assert.notEqual(second.child.pid, pid);
  assert.equal(errors.length, 1);
  assert.deepEqual(errors[0].uris, [document.uri.toString()]);
  assert.match(logs.join('\n'), /stopped unexpectedly; restarting it for 1 open document/);
  assert.equal(second.serverInfo.version, require('../../../package.json').version);
});
