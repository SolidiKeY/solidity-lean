'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {PassThrough} = require('node:stream');
const {pathToFileURL} = require('node:url');
const {RpcPeer} = require('../../../src/rpc.cjs');
const server = require('../../../src/server-features/index.cjs');

function fixture(t, files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'solidity-server-hooks-'));
  t.after(() => fs.rmSync(dir, {recursive:true, force:true}));
  for (const [name, body] of Object.entries(files)) fs.writeFileSync(path.join(dir, name), body);
  return dir;
}
// A connected peer pair: `peer` is the server side, `client` sends to it.
function pair(t) {
  const up = new PassThrough(), down = new PassThrough(), peer = new RpcPeer(up, down), client = new RpcPeer(down, up);
  t.after(() => {peer.close(); client.close(); up.destroy(); down.destroy();});
  return {peer, client};
}
const logs = client => {const out = []; client.onNotification('window/logMessage', params => out.push(params.message)); return out;};
const barrier = async (peer, client) => {peer.onRequest('test/barrier', () => true); await client.request('test/barrier', {});};

test('server features register any LSP request and notification and send notifications', async t => {
  const {peer, client} = pair(t), seen = [], log = logs(client);
  client.onNotification('example/changed', params => seen.push(['changed', params]));
  const dir = fixture(t, {
    'a.cjs': `exports.register=s=>{
      s.onRequest('textDocument/foldingRange',p=>[{startLine:p.line,endLine:p.line+1}]);
      s.onNotification('example/ping',p=>s.notify('example/changed',{echo:p.value}));
      s.addCapabilities({foldingRangeProvider:true});
      s.notify('example/changed',{early:true});
    }`
  });
  const registry = await server.register(peer, {}, dir);
  assert.deepEqual(registry.requests, ['textDocument/foldingRange']);
  assert.deepEqual(registry.notifications, ['example/ping']);
  assert.deepEqual(registry.capabilities, {foldingRangeProvider:true});
  assert.deepEqual(await client.request('textDocument/foldingRange', {line:2}), [{startLine:2, endLine:3}]);
  client.notify('example/ping', {value:7});
  await barrier(peer, client);
  assert.deepEqual(seen, [['changed', {early:true}], ['changed', {echo:7}]]);
  await registry.dispose(); await registry.dispose();
  assert.equal(peer.requests.has('textDocument/foldingRange'), false);
  assert.equal(peer.notifications.has('example/ping'), false);
  await assert.rejects(client.request('textDocument/foldingRange', {line:0}), /Method not found/);
  assert.deepEqual(log, []);
});

test('duplicates with the core or another feature roll the whole feature back', async t => {
  const {peer, client} = pair(t), log = logs(client), events = [];
  peer.onRequest('textDocument/hover', () => 'core');
  peer.onNotification('textDocument/didOpen', () => events.push('core open'));
  const dir = fixture(t, {
    'a.cjs': `exports.register=s=>{s.onRequest('textDocument/documentLink',()=>'a');s.onNotification('example/a',()=>s.service.events.push('a'));s.addCapabilities({documentLinkProvider:{resolveProvider:false}})}`,
    // b's method is claimed by the core while b awaits: detected at commit, after b returned its disposable.
    'b.cjs': `exports.register=async s=>{s.onRequest('example/b',()=>'b');s.onNotification('example/bn',()=>{});s.addCapabilities({colorProvider:true});await s.service.claim('example/b');return {dispose(){s.service.events.push('dispose b')}}}`,
    'j.cjs': `exports.register=s=>{s.onRequest('example/j',()=>'j');s.onRequest('textDocument/hover',()=>'j')}`,
    'c.cjs': `exports.register=s=>{s.onRequest('example/c',()=>'c');s.onNotification('textDocument/didOpen',()=>{})}`,
    'd.cjs': `exports.register=s=>{s.onRequest('example/d',()=>'d');s.addCapabilities({documentLinkProvider:true})}`,
    'e.cjs': `exports.register=s=>{s.onRequest('example/e',()=>'e');s.onNotification('example/a',()=>{})}`,
    'f.cjs': `exports.register=s=>{s.onRequest('textDocument/codeLens',()=>[])}`,
    'g.cjs': `exports.register=s=>{s.addCapabilities({experimental:{x:1}})}`,
    'h.cjs': `exports.register=s=>{s.onRequest('$/progress',()=>1)}`,
    'i.cjs': `exports.register=s=>{s.addCapabilities([1])}`
  });
  const registry = await server.register(peer, {events, async claim(name) {peer.onRequest(name, () => 'core');}}, dir);
  assert.deepEqual(registry.requests, ['textDocument/documentLink']);
  assert.deepEqual(registry.notifications, ['example/a']);
  assert.deepEqual(registry.capabilities, {documentLinkProvider:{resolveProvider:false}});
  assert.equal(registry.codeLens, false);
  assert.deepEqual(events, ['dispose b']);
  for (const name of ['example/c', 'example/j', 'example/d', 'example/e', 'textDocument/codeLens', '$/progress']) assert.equal(peer.requests.has(name), false, name);
  assert.equal(await client.request('textDocument/hover', {}), 'core');
  assert.equal(await client.request('example/b', {}), 'core');
  assert.equal(peer.notifications.has('example/bn'), false);
  client.notify('textDocument/didOpen', {}); client.notify('example/a', {});
  await barrier(peer, client);
  assert.deepEqual(events, ['dispose b', 'core open', 'a']);
  const failed = file => log.find(message => message.startsWith(`Server feature ${file} failed`));
  assert.match(failed('b.cjs'), /Request already registered: example\/b/);
  assert.match(failed('j.cjs'), /Request already registered: textDocument\/hover/);
  assert.match(failed('c.cjs'), /Notification already registered: textDocument\/didOpen/);
  assert.match(failed('d.cjs'), /Capability already registered: documentLinkProvider/);
  assert.match(failed('e.cjs'), /Notification already registered: example\/a/);
  assert.match(failed('f.cjs'), /registerCodeLensProvider/);
  assert.match(failed('g.cjs'), /owned by the server: experimental/);
  assert.match(failed('h.cjs'), /Invalid custom request/);
  assert.match(failed('i.cjs'), /Invalid server capabilities/);
  await registry.dispose();
  assert.equal(peer.notifications.has('example/a'), false);
  assert.equal(peer.notifications.has('textDocument/didOpen'), true);
  assert.equal(peer.requests.get('textDocument/hover')(), 'core');
});

test('a failed or disposed feature sends no notifications', async t => {
  const {peer, client} = pair(t), seen = [], held = {};
  client.onNotification('example/late', params => seen.push(params.from));
  const dir = fixture(t, {
    'a.cjs': `exports.register=s=>{s.service.held.a=s;}`,
    'b.cjs': `exports.register=s=>{s.service.held.b=s;throw Error('broken')}`
  });
  const registry = await server.register(peer, {held}, dir);
  held.a.notify('example/late', {from:'a'}); held.b.notify('example/late', {from:'b'});
  assert.throws(() => held.a.notify('', {}), /Invalid notification/);
  await registry.dispose();
  held.a.notify('example/late', {from:'a after dispose'});
  await barrier(peer, client);
  assert.deepEqual(seen, ['a']);
});

test('initialize merges feature capabilities without overriding the core and serves feature notifications', async t => {
  const {startServer} = require('../../../src/lsp-server.cjs');
  // Initialization fingerprints the SolKey build; a stub keeps this test independent of a local SolKey checkout.
  const solkey = fs.mkdtempSync(path.join(os.tmpdir(), 'solidity-server-hooks-solkey-'));
  fs.mkdirSync(path.join(solkey, 'keyext.solidity.core'), {recursive:true});
  fs.writeFileSync(path.join(solkey, 'keyext.solidity.core/build.gradle'), '// stub\n');
  const previous = process.env.SOLKEY_ROOT; process.env.SOLKEY_ROOT = solkey;
  t.after(() => {if (previous === undefined) delete process.env.SOLKEY_ROOT; else process.env.SOLKEY_ROOT = previous; fs.rmSync(solkey, {recursive:true, force:true});});
  const dir = fixture(t, {'feature.cjs': `exports.register=s=>{
    s.addCapabilities({foldingRangeProvider:true,hoverProvider:false});
    s.onRequest('textDocument/foldingRange',()=>[]);
    s.onRequest('solidityLean/example',p=>p);
    s.onNotification('example/ping',p=>s.notify('example/pong',p));
  }`});
  const original = server.register; server.register = (peer, service) => original(peer, service, dir);
  const toServer = new PassThrough(), toClient = new PassThrough(), client = new RpcPeer(toClient, toServer), instance = startServer(toServer, toClient);
  const pongs = [], log = logs(client);
  client.onNotification('example/pong', params => pongs.push(params));
  try {
    const root = path.resolve(__dirname, '../../../..');
    const result = await client.request('initialize', {rootUri:pathToFileURL(root).href, capabilities:{}, initializationOptions:{backendPath:root}});
    assert.equal(result.capabilities.foldingRangeProvider, true);
    assert.equal(result.capabilities.hoverProvider, true);
    assert.deepEqual(result.capabilities.experimental.solidityLeanRequests, ['solidityLean/example']);
    assert.match(log.join('\n'), /capability ignored; the server owns hoverProvider/);
    assert.deepEqual(await client.request('textDocument/foldingRange', {}), []);
    client.notify('example/ping', {n:1});
    assert.deepEqual(await client.request('solidityLean/example', {n:2}), {n:2});
    assert.deepEqual(pongs, [{n:1}]);
    await client.request('shutdown');
  } finally {server.register = original; client.close(); toServer.destroy(); toClient.destroy(); await instance.service?.dispose();}
});
