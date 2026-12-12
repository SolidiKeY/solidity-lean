// Dafny verification wire protocol produced by the production SolidityService
// with injected compiler and verifier boundaries; no kernel proof is claimed.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {PassThrough} = require('node:stream');
const {pathToFileURL} = require('node:url');
const {SolidityService} = require('../../../src/lsp-server.cjs');
const {RpcPeer} = require('../../../src/rpc.cjs');
const gutter = require('../../../src/server-features/verification-gutter.cjs');

const hash = text => createHash('sha256').update(text).digest('hex');
const S = gutter.PublishedVerificationStatus, L = gutter.LineVerificationStatus, M = gutter.methods;
const source = ['contract C {', '  function f() public {', '    uint x = 1;', '  }', '', '  function g(uint a) public {', '  }', '}', ''].join('\n');
// A minimal solc-shaped AST with exact byte ranges for the two functions.
function ast(text) {
  const fn = (name, id) => {
    const start = text.indexOf('function ' + name), end = text.indexOf('}', start) + 1;
    return {nodeType: 'FunctionDefinition', id, name, kind: 'function', src: `${start}:${end - start}:0`, nameLocation: `${start + 9}:${name.length}:0`, parameters: {parameters: []}};
  };
  const functions = [...text.matchAll(/function (\w+)/g)].map((match, index) => fn(match[1], 10 + index));
  return {nodeType: 'SourceUnit', id: 1, src: `0:${text.length}:0`, nodes: [{nodeType: 'ContractDefinition', id: 2, name: 'C', src: `0:${text.lastIndexOf('}') + 1}:0`, nameLocation: '9:1:0', nodes: functions}]};
}
function setup(t, testing = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'gutter-protocol-')), events = [], handlers = new Map(), logs = [];
  const service = new SolidityService({notify: (method, params) => events.push({method, params}), requests: new Map()}, root, {automaticVerification: 'never'},
    {fingerprint: () => 'fixed', analyze: async doc => ({sourceHash: hash(doc.text), rawAst: ast(doc.text), diagnostics: []}), ...testing});
  const server = {service, notify: (method, params) => method === 'window/logMessage' ? logs.push(params.message) : events.push({method, params}), onRequest: (name, handler) => handlers.set(name, handler)};
  const feature = gutter.register(server);
  t.after(async () => {await feature.dispose(); await service.dispose(); fs.rmSync(root, {recursive: true, force: true});});
  const uri = pathToFileURL(path.join(root, 'C.sol')).href;
  const open = (text = source, version = 1) => {const doc = service.open({uri, version, text}); clearTimeout(doc.timer); return doc;};
  const of = method => events.filter(event => event.method === method).map(event => event.params);
  const row = (doc, name, status, extra = {}) => {
    const node = doc.index.nodes.find(n => n.nodeType === 'FunctionDefinition' && n.name === name);
    return {source: doc.path, sourceHash: hash(doc.text), contract: 'C', function: name, signature: name === 'g' ? 'g(uint256)' : name + '()', status, sourceId: node.id, range: doc.index.nodeRange(node), ...extra};
  };
  return {service, events, handlers, logs, uri, open, of, row, feature, root};
}
const position = (line, character) => ({line, character});
const settle = () => new Promise(resolve => setImmediate(resolve));

test('open publishes the server version once, stale symbols and an empty gutter', async t => {
  const e = setup(t), doc = e.open();
  await e.service.analyze(doc);
  assert.deepEqual(e.of(M.version), [require('../../../package.json').version]);
  assert.deepEqual(e.of(M.symbolStatus), [{uri: e.uri, version: 1, sourceHash: hash(source), namedVerifiables: [
    {nameRange: {start: position(1, 11), end: position(1, 12)}, status: S.Stale},
    {nameRange: {start: position(5, 11), end: position(5, 12)}, status: S.Stale}]}]);
  assert.deepEqual(e.of(M.gutter), [{uri: e.uri, version: 1, sourceHash: hash(source), perLineStatus: new Array(9).fill(L.Nothing)}]);
  assert.deepEqual(e.of(M.started), []); assert.deepEqual(e.of(M.completed), []);
  // The core notifications are untouched and still precede the projection.
  assert.equal(e.events.filter(event => event.method === 'solidityLean/status').at(-1).params.state, 'ready');
  assert.deepEqual(e.logs, []);
});

test('verifySymbol replies once scheduled; only the named function reports Running, then its outcome', async t => {
  let release; const gate = new Promise(resolve => {release = resolve;}), tasks = [];
  const e = setup(t, {verify: async task => {tasks.push(task.options); await gate; return {results: [e.row(e.service.docs.get(e.uri), 'f', 'proved')], errors: []};}});
  e.open();
  assert.equal(await e.handlers.get(M.verifySymbol)({textDocument: {uri: e.uri, version: 1}, position: position(1, 11)}, 1), true);
  await settle(); await settle();
  assert.equal(tasks.length, 1); assert.equal(tasks[0].contract, 'C'); assert.equal(tasks[0].function, 'f');
  assert.deepEqual(e.of(M.started), [{uri: e.uri, version: 1, sourceHash: hash(source)}]);
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Running, S.Stale]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, L.Scheduled, L.Scheduled, L.Scheduled, 0, 0, 0, 0, 0]);
  assert.deepEqual(e.of(M.completed), []);
  release(); await e.service.docs.get(e.uri).verifyPromise; await settle();
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Correct, S.Stale]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, L.Verified, L.Verified, L.Verified, 0, 0, 0, 0, 0]);
  assert.deepEqual(e.of(M.completed), [{uri: e.uri, version: 1, sourceHash: hash(source), verified: true}]);
  assert.deepEqual(e.of(M.started).length, 1);
  assert.deepEqual(e.logs, []);
});

test('a document job queues every symbol without fabricating Running, and a failure marks its context', async t => {
  let release; const gate = new Promise(resolve => {release = resolve;});
  const e = setup(t, {verify: async () => {await gate; const doc = e.service.docs.get(e.uri); return {results: [e.row(doc, 'f', 'proved'), e.row(doc, 'g', 'error', {reason: 'injected'})], errors: []};}});
  e.open();
  const pending = e.service.verify(e.uri, {});
  await settle(); await settle();
  assert.deepEqual(e.of(M.started), [{uri: e.uri, version: 1, sourceHash: hash(source)}]);
  for (const packet of e.of(M.symbolStatus)) assert.ok(!packet.namedVerifiables.some(v => v.status === S.Running));
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Queued, S.Queued]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, 1, 1, 1, 0, 1, 1, 0, 0]);
  release(); await pending;
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Correct, S.Error]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, L.Verified, L.Verified, L.Verified, 0, L.AssertionFailed, L.ErrorContext, 0, 0]);
  assert.deepEqual(e.of(M.completed), [{uri: e.uri, version: 1, sourceHash: hash(source), verified: false}]);
});

test('an edit keeps earlier outcomes as obsolete lines and stale symbols; re-verification shows verifying', async t => {
  let release = () => {}, gate = Promise.resolve();
  const e = setup(t, {verify: async () => ({results: [], errors: []})});
  e.open();
  e.service.testing.verify = async task => {await gate; const doc = e.service.docs.get(e.uri); return {results: task.options.function ? [e.row(doc, 'g', 'proved')] : [e.row(doc, 'f', 'proved'), e.row(doc, 'g', 'error')], errors: []};};
  await e.service.verify(e.uri, {});
  e.service.change({textDocument: {uri: e.uri, version: 2}, contentChanges: [{range: {start: position(0, 0), end: position(0, 0)}, text: '\n'}]});
  const doc = e.service.docs.get(e.uri); clearTimeout(doc.timer);
  await e.service.analyze(doc);
  const stale = e.of(M.symbolStatus).at(-1);
  assert.equal(stale.version, 2);
  assert.deepEqual(stale.namedVerifiables.map(v => [v.nameRange.start.line, v.status]), [[2, S.Stale], [6, S.Stale]]);
  assert.deepEqual(e.of(M.gutter).at(-1), {uri: e.uri, version: 2, sourceHash: hash('\n' + source), perLineStatus: [0, 0, L.VerifiedObsolete, L.VerifiedObsolete, L.VerifiedObsolete, 0, L.AssertionFailedObsolete, L.ErrorContextObsolete, 0, 0]});
  gate = new Promise(resolve => {release = resolve;});
  assert.equal(await e.handlers.get(M.verifySymbol)({textDocument: {uri: e.uri}, position: position(7, 2)}, 2), true, 'a position inside the body resolves to its function');
  await settle(); await settle();
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Running]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, 0, 201, 201, 201, 0, L.AssertionFailedVerifying, L.ErrorContextVerifying, 0, 0]);
  release(); await doc.verifyPromise; await settle();
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Correct]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, [0, 0, 201, 201, 201, 0, L.Verified, L.Verified, 0, 0]);
  assert.deepEqual(e.of(M.completed).at(-1), {uri: e.uri, version: 2, sourceHash: hash('\n' + source), verified: true});
});

test('cancelVerifySymbol aborts only a job that covers the symbol and closes the bracket unverified', async t => {
  const e = setup(t, {verify: (task, signal) => new Promise((resolve, reject) => signal.addEventListener('abort', () => reject(Object.assign(new Error('Request cancelled'), {code: -32800})), {once: true}))});
  e.open();
  const cancel = e.handlers.get(M.cancelVerifySymbol), at = (line, character) => ({textDocument: {uri: e.uri}, position: position(line, character)});
  assert.equal(await cancel(at(1, 11), 1), false, 'nothing is running yet');
  assert.equal(await e.handlers.get(M.verifySymbol)(at(1, 11), 2), true);
  await settle(); await settle();
  const doc = e.service.docs.get(e.uri), running = doc.verifyPromise;
  assert.ok(running);
  assert.equal(await cancel(at(5, 11), 3), false, 'g is not part of the job');
  assert.equal(doc.verifyAbort.signal.aborted, false);
  assert.equal(await cancel(at(1, 11), 4), true);
  await assert.rejects(running, error => error.code === -32800);
  await settle();
  assert.deepEqual(e.of(M.started).length, 1);
  assert.deepEqual(e.of(M.completed), [{uri: e.uri, version: 1, sourceHash: hash(source), verified: false}]);
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Stale]);
  assert.equal(await cancel(at(1, 11), 5), false, 'the job is already cancelled');
  assert.deepEqual(e.logs, [], 'a cancelled symbol verification is not logged as a failure');
});

test('a compiler failure reports resolution-error lines, and no symbol can be verified', async t => {
  const broken = 'contract C {\n  function f( public {}\n}\n';
  const e = setup(t, {analyze: async doc => {
    if (doc.text === broken) throw Object.assign(new Error('compile failed'), {diagnostics: [{severity: 'error', errorCode: '2314', message: 'Expected )', formattedMessage: 'ParserError: Expected )', sourceLocation: {start: 26, end: 32}}]});
    return {sourceHash: hash(doc.text), rawAst: ast(doc.text), diagnostics: []};
  }});
  const doc = e.open(broken);
  await assert.rejects(e.service.analyze(doc));
  assert.deepEqual(e.of(M.gutter), [{uri: e.uri, version: 1, sourceHash: hash(broken), perLineStatus: [0, L.ResolutionError, 0, 0]}]);
  assert.deepEqual(e.of(M.symbolStatus), []);
  assert.equal(await e.handlers.get(M.verifySymbol)({textDocument: {uri: e.uri}, position: position(1, 11)}, 1), false);
  assert.deepEqual(e.of(M.started), []);
});

test('verify and cancel requests refuse malformed, foreign, stale and symbol-free targets', async t => {
  const calls = [], e = setup(t, {verify: async () => {calls.push(1); return {results: [], errors: []};}});
  e.open();
  for (const name of [M.verifySymbol, M.cancelVerifySymbol]) {
    const handler = e.handlers.get(name);
    for (const bad of [null, {}, {textDocument: {uri: e.uri}}, {textDocument: {uri: e.uri}, position: {line: -1, character: 0}}, {textDocument: {uri: 7}, position: position(0, 0)}, {textDocument: {uri: e.uri, version: 'x'}, position: position(0, 0)}])
      await assert.rejects(Promise.resolve().then(() => handler(bad, 1)), error => error.code === -32602, name);
    assert.equal(await handler({textDocument: {uri: 'file:///unknown.sol'}, position: position(1, 11)}, 1), false);
    assert.equal(await handler({textDocument: {uri: e.uri, version: 9}, position: position(1, 11)}, 1), false);
    assert.equal(await handler({textDocument: {uri: e.uri}, position: position(0, 3)}, 1), false, 'the contract header is not a verifiable');
  }
  assert.equal(calls.length, 0);
  assert.equal(e.service.requests.size, 0);
});

test('a cached result still gets its started/completed bracket; listing jobs get none', async t => {
  const e = setup(t, {verify: async task => {const doc = e.service.docs.get(e.uri); return {results: [e.row(doc, 'f', task.options.listing ? 'ready' : 'proved'), e.row(doc, 'g', task.options.listing ? 'ready' : 'proved')], errors: []};}});
  e.open();
  await e.service.verify(e.uri, {});
  assert.deepEqual(e.of(M.completed), [{uri: e.uri, version: 1, sourceHash: hash(source), verified: true}]);
  await e.service.verify(e.uri, {});
  assert.equal(e.service.hits, 1);
  assert.deepEqual(e.of(M.started).length, 2); assert.deepEqual(e.of(M.completed).length, 2);
  await e.service.verify(e.uri, {listing: true});
  assert.deepEqual(e.of(M.started).length, 2); assert.deepEqual(e.of(M.completed).length, 2);
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Stale], 'a listing reports nothing decided');
});

test('the feature is discovered by the server registry, observes without wrapping notify, and disposal unsubscribes', async t => {
  const up = new PassThrough(), down = new PassThrough(), peer = new RpcPeer(up, down), client = new RpcPeer(down, up), logs = [];
  t.after(() => {peer.close(); client.close(); up.destroy(); down.destroy();});
  client.onNotification('window/logMessage', params => logs.push(params.message));
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'gutter-registry-'));
  const service = new SolidityService(peer, root, {automaticVerification: 'never'}, {fingerprint: () => 'fixed', analyze: async doc => ({sourceHash: hash(doc.text), rawAst: ast(doc.text), diagnostics: []})});
  t.after(async () => {await service.dispose(); fs.rmSync(root, {recursive: true, force: true});});
  const prototype = service.notify;
  const registry = await require('../../../src/server-features/index.cjs').register(peer, service);
  for (const name of [M.verifySymbol, M.cancelVerifySymbol]) assert.ok(registry.requests.includes(name), name);
  assert.equal(registry.codeLens, true);
  // Features subscribe to document status; none replaces the service's notify.
  assert.equal(service.notify, prototype); assert.equal(Object.hasOwn(service, 'notify'), false);
  assert.ok(service.documentStatusListeners.size > 0);
  const seen = [];
  for (const name of [M.version, M.symbolStatus, M.gutter]) client.onNotification(name, params => seen.push(name));
  const uri = pathToFileURL(path.join(root, 'C.sol')).href, doc = service.open({uri, version: 1, text: source}); clearTimeout(doc.timer);
  await service.analyze(doc);
  assert.equal(await client.request(M.verifySymbol, {textDocument: {uri}, position: position(0, 0)}), false);
  assert.deepEqual([...new Set(seen)].sort(), [M.version, M.symbolStatus, M.gutter].sort());
  assert.ok(!logs.some(message => /failed/.test(message)), logs.join('\n'));
  await registry.dispose();
  assert.equal(service.notify, prototype); assert.equal(Object.hasOwn(service, 'notify'), false);
  assert.equal(service.documentStatusListeners.size, 0);
  await assert.rejects(client.request(M.verifySymbol, {textDocument: {uri}, position: position(0, 0)}), /Method not found/);
});

test('a job replaced by another closes its bracket before the next one starts', async t => {
  let release; const gate = new Promise(resolve => {release = resolve;});
  const e = setup(t, {verify: async task => {await gate; return {results: [e.row(e.service.docs.get(e.uri), task.options.function, 'proved')], errors: []};}});
  e.open();
  const verify = e.handlers.get(M.verifySymbol), bracket = () => e.events.filter(event => [M.started, M.completed].includes(event.method)).map(event => event.method === M.started ? 'started' : 'completed ' + event.params.verified);
  assert.equal(await verify({textDocument: {uri: e.uri}, position: position(1, 11)}, 1), true);
  await settle(); await settle();
  const first = e.service.docs.get(e.uri).verifyPromise;
  assert.equal(await verify({textDocument: {uri: e.uri}, position: position(5, 11)}, 2), true);
  await settle(); await settle();
  assert.deepEqual(bracket(), ['started', 'completed false', 'started']);
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Running]);
  release(); await assert.rejects(first); await e.service.docs.get(e.uri).verifyPromise; await settle();
  assert.deepEqual(bracket(), ['started', 'completed false', 'started', 'completed true']);
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Correct]);
});

test('only reported failures are errors; undecided rows stay stale and draw no error', async t => {
  const e = setup(t, {verify: async () => {const doc = e.service.docs.get(e.uri); return {results: [e.row(doc, 'f', 'unsupported'), e.row(doc, 'g', 'proved', {preconditions: 'unknown'})], errors: []};}});
  e.open();
  await e.service.verify(e.uri, {});
  assert.ok(e.service.docs.get(e.uri).report.results.every(row => row.range && row.range.start.line > 0), 'rows carry real ranges');
  assert.deepEqual(e.of(M.symbolStatus).at(-1).namedVerifiables.map(v => v.status), [S.Stale, S.Stale]);
  assert.deepEqual(e.of(M.gutter).at(-1).perLineStatus, new Array(9).fill(L.Nothing));
  assert.equal(e.of(M.completed).at(-1).verified, false);
  for (const status of ['pending', 'notRun', 'excluded', 'skipped', 'internal', 'ready']) assert.equal(gutter.outcome({status}), null, status);
  assert.equal(gutter.outcome({status: 'refuted'}), 'error'); assert.equal(gutter.outcome({status: 'error'}), 'error'); assert.equal(gutter.outcome({status: 'proved', verification: 'direct'}), 'correct');
});

test('renamed or reordered declarations drop earlier outcomes instead of inheriting them', async t => {
  const e = setup(t, {verify: async () => {const doc = e.service.docs.get(e.uri); return {results: [e.row(doc, 'f', 'proved'), e.row(doc, 'g', 'error')], errors: []};}});
  e.open();
  await e.service.verify(e.uri, {});
  const text = source.replace('function f', 'function h').replace('function g', 'function f');
  e.service.change({textDocument: {uri: e.uri, version: 2}, contentChanges: [{text}]});
  const doc = e.service.docs.get(e.uri); clearTimeout(doc.timer);
  await e.service.analyze(doc);
  assert.deepEqual(e.of(M.gutter).at(-1), {uri: e.uri, version: 2, sourceHash: hash(text), perLineStatus: new Array(9).fill(L.Nothing)});
});

test('after one symbol is verified the other declarations keep their lens, and a running job shows Cancel', async t => {
  const {forDocument} = require('../../../src/server-features/code-lens.cjs');
  let release; const gate = new Promise(resolve => {release = resolve;}); let hold = false;
  const e = setup(t, {verify: async task => {if (hold) await gate; return {results: [e.row(e.service.docs.get(e.uri), task.options.function, 'proved')], errors: []};}});
  e.open();
  const titles = () => forDocument(e.service, {textDocument: {uri: e.uri}}).map(value => [value.range.start.line, value.command.title]).sort((a, b) => a[0] - b[0]);
  const verify = e.handlers.get(M.verifySymbol);
  assert.equal(await verify({textDocument: {uri: e.uri}, position: position(1, 11)}, 1), true);
  await e.service.docs.get(e.uri).verifyPromise; await settle();
  assert.deepEqual(titles(), [[1, 'Verify'], [1, 'proved (time unavailable)'], [5, 'Verify']]);
  hold = true;
  assert.equal(await verify({textDocument: {uri: e.uri}, position: position(5, 11)}, 2), true);
  await settle(); await settle();
  assert.deepEqual(titles(), [[1, 'Verify'], [1, 'proved (time unavailable)'], [5, 'Cancel'], [5, 'verification in progress']]);
  release(); await e.service.docs.get(e.uri).verifyPromise;
});

test('a method collision at registration leaves the service untouched', () => {
  const listeners = new Set(), service = {docs: new Map(), notify() {}, onDocumentStatus(listener) {listeners.add(listener); return {dispose() {listeners.delete(listener);}};}}, original = service.notify;
  assert.throws(() => gutter.register({service, notify() {}, onRequest() {throw new Error('Request already registered');}}), /already registered/);
  assert.equal(service.notify, original); assert.equal(Object.hasOwn(service, 'notify'), true); assert.equal(listeners.size, 0);
});

test('the document-status hook reports each published status and diagnostics batch once, after it is sent', async t => {
  const e = setup(t), doc = e.open(), seen = [];
  const core = () => e.events.filter(event => ['solidityLean/status', 'textDocument/publishDiagnostics'].includes(event.method));
  const throwing = e.service.onDocumentStatus(() => {throw new Error('probe broken');});
  const probe = e.service.onDocumentStatus((method, params) => seen.push({method, params, sent: core().at(-1)?.params === params}));
  await e.service.analyze(doc);
  assert.deepEqual(seen.map(item => [item.method, item.params.state]), core().map(event => [event.method, event.params.state]));
  assert.ok(seen.length >= 2 && seen.every(item => item.sent), 'each listener call follows the published message');
  // A failing listener is reported and does not stop later listeners or the gutter.
  assert.ok(e.events.some(event => event.method === 'window/logMessage' && /probe broken/.test(event.params.message)));
  assert.equal(e.of(M.symbolStatus).length, 1);
  throwing.dispose(); probe.dispose();
  const before = seen.length; e.service.status(doc, 'compiling');
  assert.equal(seen.length, before, 'a disposed listener hears nothing');
  assert.throws(() => e.service.onDocumentStatus(null), /must be a function/);
});
