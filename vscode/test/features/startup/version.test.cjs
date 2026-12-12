// Dafny wire alias of the server version (features/version.cjs).
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {EventEmitter} = require('node:events');
const version = require('../../../src/features/version.cjs');
const {LanguageServers} = require('../../../src/lsp-client.cjs');

function harness(identity) {
  const listeners = new Map(), logs = [], service = new EventEmitter();
  const services = {service, identity, output: {appendLine: line => logs.push(line)}, onNotification(method, handler) {
    listeners.set(method, handler); return {dispose() {listeners.delete(method);}};
  }};
  return {listeners, logs, service, services, send: params => listeners.get(version.method)?.(params)};
}

test('the alias is the exact Dafny wire method and accepts a bounded version string', () => {
  assert.equal(version.method, 'dafnyLanguageServerVersionReceived');
  assert.equal(version.parseVersion('0.5.5'), '0.5.5');
  assert.equal(version.parseVersion({version: '1.2.3-rc.1'}), '1.2.3-rc.1');
  for (const bad of [undefined, null, 5, '', 'v1.2.3', '1.2', '1.2.3 ', '1.2.3\n', {version: 7}, '1.2.3-' + 'x'.repeat(200)]) assert.equal(version.parseVersion(bad), null, String(bad));
});

test('an agreeing alias is recorded; a disagreeing one is logged and the identity kept', () => {
  const h = harness({serverInfo: {name: 'Solidity Lean Language Server', version: '0.5.5'}});
  const feature = version.activate({}, h.services);
  h.send('0.5.5');
  assert.equal(feature.state.received, '0.5.5');
  assert.deepEqual(h.logs, []);
  h.send('9.9.9');
  assert.equal(feature.state.mismatches, 1);
  assert.match(h.logs[0], /9\.9\.9 through dafnyLanguageServerVersionReceived, but its identity is 0\.5\.5; keeping the identity/);
  // A later identity (a restarted server) replaces the comparison point.
  h.service.emit('identity', {serverInfo: {version: '9.9.9'}});
  h.send('9.9.9');
  assert.equal(feature.state.mismatches, 1);
  feature.dispose();
});

test('malformed aliases are ignored, an unknown identity is not compared, and disposal stops both listeners', () => {
  const h = harness({serverInfo: {version: 'unknown'}});
  const feature = version.activate({}, h.services);
  h.send({version: 'not-a-version'});
  h.send('1.0.0');
  assert.equal(feature.state.malformed, 1);
  assert.equal(feature.state.mismatches, 0);
  assert.equal(feature.state.received, '1.0.0');
  feature.dispose();
  assert.equal(h.service.listenerCount('identity'), 0);
  h.send('2.0.0');
  assert.equal(feature.state.received, '1.0.0');
});

test('the alias is subscribed through LanguageServers.onNotification and released on disposal', async () => {
  const servers = new LanguageServers(() => ({}));
  const feature = version.activate({}, {service: servers, identity: {serverInfo: {version: '0.5.5'}}, output: {appendLine() {}}, onNotification: (method, handler) => servers.onNotification(method, handler)});
  // A registry-owned subscription; the registry disposes it with the feature.
  assert.ok(servers.listeners.has(version.method));
  servers.dispatch(version.method, '0.5.5');
  assert.equal(feature.state.received, '0.5.5');
  feature.dispose();
  servers.dispatch(version.method, '7.7.7');
  assert.equal(feature.state.received, '0.5.5');
  await servers.dispose();
});
