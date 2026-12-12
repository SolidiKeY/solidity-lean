/* Ghost highlighting: dafny/ghost/diagnostics producer (server feature) and the
 * decoration consumer (client feature). Injected compiler; no kernel proofs. */
'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const {PassThrough} = require('node:stream');
const {ghostRanges, ghostDiagnostics} = require('../../../src/diagnostic-state.cjs');
const producer = require('../../../src/server-features/ghost-diagnostics.cjs');
const consumer = require('../../../src/features/ghost-diagnostics.cjs');
const {RpcPeer} = require('../../../src/rpc.cjs');
const serverFeatures = require('../../../src/server-features/index.cjs');
const {range, server, host, hash} = require('./fixture.cjs');

const spec = [
  '/// @notice Counter',
  '/// @custom:key invariant x >= 0',
  'contract C {',
  '  uint x;',
  '  /// @custom:key ensures x == \\old(x) + 1',
  '  ///   && true',
  '  /// @dev not ghost',
  '  function f() public { x += 1; }',
  '  /**',
  '   * @notice also not ghost',
  '   * @custom:key requires x < 10',
  '   *   && x >= 0',
  '   * @return nothing',
  '   */',
  '  function g() public {}',
  '  // @custom:key plain comments are not NatSpec',
  '  string s = "/// @custom:key inside a string";',
  '}'
].join('\n');
const slices = (source, ranges) => ranges.map(r => {
  const lines = source.split('\n');
  return r.start.line === r.end.line ? lines[r.start.line].slice(r.start.character, r.end.character) : [lines[r.start.line].slice(r.start.character), ...lines.slice(r.start.line + 1, r.end.line), lines[r.end.line].slice(0, r.end.character)].join('\n');
});

test('ghost ranges cover exactly the SolKey specification tags, with continuations, in NatSpec only', () => {
  assert.deepEqual(slices(spec, ghostRanges(spec)), [
    '/// @custom:key invariant x >= 0',
    '/// @custom:key ensures x == \\old(x) + 1',
    '///   && true',
    '@custom:key requires x < 10\n   *   && x >= 0'
  ]);
  assert.deepEqual(ghostRanges('contract C {}'), []);
  assert.deepEqual(ghostRanges(null), []);
  assert.deepEqual(slices('/** @custom:key ensures true */', ghostRanges('/** @custom:key ensures true */')), ['@custom:key ensures true']);
  // CRLF and astral characters keep UTF-16 positions.
  const crlf = '// 😀\r\n/// @custom:key box\r\ncontract C {}';
  assert.deepEqual(ghostRanges(crlf), [range(1, 0, 1, 19)]);
  // A continuation after a non-ghost tag or a gap line is not ghost.
  assert.deepEqual(ghostRanges('/// @dev x\n///   more\n/// @custom:key box\n\n///   detached'), [range(2, 0, 2, 19)]);
  // Other custom tags (names may contain '-') and code between comments end ghost text.
  assert.deepEqual(ghostRanges('/// @custom:key-other foo\n/// @custom:keyword x'), []);
  assert.deepEqual(ghostRanges('/// @custom:key a\nfoo(); /// note'), [range(0, 0, 0, 17)]);
  // Linear scan: a large spec-heavy file stays fast.
  const big = Array.from({length: 4000}, (_, i) => `/// @custom:key ensures x == ${i}\n// plain ${i}\nfunction f${i}() {}`).join('\n');
  const started = Date.now(), many = ghostRanges(big);
  assert.equal(many.length, 4000); assert.deepEqual(many[3999], range(11997, 0, 11997, 33));
  assert.ok(Date.now() - started < 1000, 'ghostRanges must not be quadratic');
  assert.deepEqual(ghostDiagnostics('/// @custom:key box')[0], {range: range(0, 0, 0, 19), severity: 4, source: 'Solidity Lean', message: 'Ghost specification: checked by the verifier, erased from compiled code'});
});

test('protocol: the server follows each publishDiagnostics with a dafny/ghost/diagnostics batch for that text', async t => {
  const s = server(t, {source: spec, features: [producer]});
  const doc = s.open();
  await s.service.analyze(doc); await s.flush();
  let ghost = s.published(producer.method);
  assert.equal(ghost.length, 1);
  assert.deepEqual(Object.keys(ghost[0]).sort(), ['diagnostics', 'sourceHash', 'synchronizationId', 'uri', 'version']);
  assert.equal(ghost[0].uri, s.uri); assert.equal(ghost[0].version, 1); assert.equal(ghost[0].sourceHash, hash(spec));
  assert.deepEqual(ghost[0].diagnostics.map(d => d.range), ghostRanges(spec));
  assert.ok(ghost[0].diagnostics.every(d => d.severity === 4));
  // Same text and version: no duplicate batch.
  s.service.diagnostics(doc, []); await s.flush();
  assert.equal(s.published(producer.method).length, 1);
  // An edit publishes migrated diagnostics and then the batch for the new version.
  s.change(2, [{range: range(1, 0, 1, 0), text: '\n'}]); await s.flush();
  ghost = s.published(producer.method).at(-1);
  assert.equal(ghost.version, 2); assert.deepEqual(ghost.diagnostics[0].range, range(2, 0, 2, 32));
  // Two edits before the microtask: only the current version is announced.
  s.change(3, [{range: range(0, 0, 0, 0), text: '\n'}]); s.change(4, [{range: range(0, 0, 0, 0), text: '\n'}]); await s.flush();
  assert.deepEqual(s.published(producer.method).slice(-1).map(g => g.version), [4]);
  assert.equal(s.published(producer.method).filter(g => g.version === 3).length, 0);
  // Batches carry the client's synchronization identity.
  s.service.docs.get(s.uri).synchronizationId = 'sync-a'; s.service.diagnostics(s.service.docs.get(s.uri), []); await s.flush();
  assert.equal(s.published(producer.method).at(-1).synchronizationId, 'sync-a');
  // Close: one empty batch, and the next open of the same text is announced again.
  s.service.close(s.uri); await s.flush();
  assert.deepEqual(s.published(producer.method).at(-1), {uri: s.uri, version: 4, synchronizationId: 'sync-a', diagnostics: []});
  const reopened = s.open(4); await s.service.analyze(reopened); await s.flush();
  assert.equal(s.published(producer.method).at(-1).diagnostics.length, ghostRanges(reopened.text).length);
});

test('the producer is discovered by the server feature registry, follows the document-status hook without wrapping notify, and disposal unsubscribes', async t => {
  const s = server(t, {source: spec});
  const up = new PassThrough(), down = new PassThrough(), peer = new RpcPeer(up, down), client = new RpcPeer(down, up), seen = [];
  t.after(() => {peer.close(); client.close(); up.destroy(); down.destroy();});
  client.onNotification(producer.method, params => seen.push(params));
  const before = s.service.notify;
  const registry = await serverFeatures.register(peer, s.service);
  assert.equal(s.service.notify, before); assert.equal(Object.hasOwn(s.service, 'notify'), false);
  assert.ok(s.service.documentStatusListeners.size > 0);
  const doc = s.open(); await s.service.analyze(doc); await s.flush();
  peer.onRequest('test/barrier', () => true); await client.request('test/barrier', {});
  assert.equal(seen.length, 1); assert.deepEqual(seen[0].diagnostics.map(d => d.range), ghostRanges(spec));
  // A closed service publishes nothing, so no ghost batch follows.
  s.service.closed = true; s.service.diagnostics(s.service.docs.get(s.uri), []); await s.flush();
  await client.request('test/barrier', {}); assert.equal(seen.length, 1); s.service.closed = false;
  await registry.dispose();
  assert.equal(Object.hasOwn(s.service, 'notify'), false); assert.equal(s.service.notify, before);
  assert.equal(s.service.documentStatusListeners.size, 0);
  s.change(2, [{range: range(0, 0, 0, 0), text: '\n'}]); await s.flush();
  await client.request('test/barrier', {});
  assert.equal(seen.length, 1);
});

test('client: ghost ranges decorate only their document version, follow edits and clear on close', async t => {
  const h = host(); t.after(h.dispose);
  consumer.activate(h.context, h.services);
  assert.equal(h.types.length, 1); assert.equal(h.types[0].options.opacity, '0.5');
  const receive = h.notifications.get(consumer.method), uri = 'file:///C.sol';
  const doc = h.document(uri, spec), editor = h.show(doc), type = h.types[0];
  assert.deepEqual(h.last(uri, type), []);
  const batch = (version, body = doc.text) => ({uri, version, sourceHash: hash(body), diagnostics: ghostDiagnostics(body)});
  receive(batch(1));
  assert.deepEqual(h.last(uri, type), ghostRanges(spec));
  // A batch for another version or other text is ignored.
  receive({...batch(1), version: 0, diagnostics: [{range: range(0, 0, 0, 1)}]});
  receive({...batch(1), sourceHash: hash('other'), diagnostics: [{range: range(0, 0, 0, 1)}]});
  assert.deepEqual(h.last(uri, type), ghostRanges(spec));
  // An insertion before the ghost text moves it; an edit inside a ghost range drops that range.
  h.edit(doc, '\n' + doc.text);
  assert.deepEqual(h.last(uri, type), ghostRanges('\n' + spec));
  h.edit(doc, doc.text.replace('invariant x >= 0', 'invariant x >= 1'));
  assert.deepEqual(h.last(uri, type), ghostRanges('\n' + spec).slice(1));
  // The server's batch for the edited text restores the full set.
  receive(batch(doc.version)); assert.deepEqual(h.last(uri, type), ghostRanges(doc.text));
  // Switching editors re-applies the stored ranges.
  const other = h.document('file:///D.sol', 'contract D {}'), otherEditor = h.show(other);
  assert.deepEqual(h.last('file:///D.sol', type), []);
  h.fire('active', editor); assert.deepEqual(h.last(uri, type), ghostRanges(doc.text));
  // The setting turns decoration off without discarding data.
  h.config.markGhostStatements = false; h.fire('configuration', {affectsConfiguration: key => key === 'solidityLean.markGhostStatements'});
  assert.deepEqual(h.last(uri, type), []);
  h.config.markGhostStatements = true; h.fire('configuration', {affectsConfiguration: () => true});
  assert.deepEqual(h.last(uri, type), ghostRanges(doc.text));
  // Close forgets the batch; a reopened document at the same version starts empty, and a late old batch for a closed URI is dropped.
  const version = doc.version; h.close(doc);
  receive(batch(version, spec));
  const reopened = h.document(uri, doc.text, version); h.show(reopened);
  assert.deepEqual(h.last(uri, type), []);
  void otherEditor;
  // An editor revealed beside the active one without focus is decorated too.
  const third = h.document('file:///E.sol', spec);
  receive({uri: 'file:///E.sol', version: 1, sourceHash: hash(spec), diagnostics: ghostDiagnostics(spec)});
  h.reveal(third);
  assert.deepEqual(h.last('file:///E.sol', type), ghostRanges(spec));
});

test('client: the decoration type and listeners are owned by the feature registry', async t => {
  const fs = require('node:fs'), os = require('node:os'), path = require('node:path');
  const only = fs.mkdtempSync(path.join(os.tmpdir(), 'ghost-registry-'));
  t.after(() => fs.rmSync(only, {recursive: true, force: true}));
  fs.writeFileSync(path.join(only, 'ghost.cjs'), `module.exports=require(${JSON.stringify(require.resolve('../../../src/features/ghost-diagnostics.cjs'))});`);
  const h = host(), registry = require('../../../src/features/index.cjs'), created = [], listened = [];
  h.vscode.commands = {registerCommand: () => ({dispose() {}})};
  h.vscode.window.createTextEditorDecorationType = options => {const type = {options, disposed: 0, dispose() {this.disposed++;}}; created.push(type); return type;};
  const service = {onNotification(method) {listened.push(method); return {dispose() {listened.splice(listened.indexOf(method), 1);}};}};
  const scoped = registry.create(h.context, {vscode: h.vscode, service, output: {appendLine: message => assert.fail(message)}, contributed: []}, only);
  await scoped.start();
  assert.deepEqual(listened, [consumer.method]); assert.equal(created.length, 1);
  await scoped.dispose();
  assert.deepEqual(listened, []); assert.equal(created[0].disposed, 1);
});
