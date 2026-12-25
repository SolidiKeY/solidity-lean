"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {requireAssertion, nativePrerequisites, registrations, source} = require('../../parity/row-context.cjs');
test('row assertion lookup requires exact file and name and preserves skips', () => {
  const observed = {assertions: [{file: 'a', name: 'one', status: 'pass'}, {file: 'a', name: 'two', status: 'skip'}]};
  assert.equal(requireAssertion(observed, 'a', 'one').status, 'pass');
  assert.equal(requireAssertion(observed, 'b', 'one').status, 'missing');
  assert.equal(requireAssertion(observed, 'a', 'two').status, 'skip');
  observed.assertions.push({file: 'a', name: 'one', status: 'pass'});
  assert.equal(requireAssertion(observed, 'a', 'one').status, 'missing');
});
test('row source reader refuses escaped paths', () => {
  assert.throws(() => source('../dp1-editor-parity-result.json'), /escapes checkout/);
});
test('injected production feature activation exposes actual virtual obligation provider', async () => {
  const result = await registrations();
  assert.ok(result.commands.includes('solidityLean.showObligation'));
  assert.ok(result.providers.some(row => row.api === 'workspace.registerTextDocumentContentProvider' && row.args[0] === 'solidity-lean-obligation'));
});
test('injected activation registers notification and diagnostic-change features without claiming a paired session', async () => {
  const result = await registrations();
  assert.ok(result.events.includes('languages.onDidChangeDiagnostics'));
  assert.equal(result.scope, 'injected controller and optional feature registry');
  const prerequisites = nativePrerequisites();
  assert.equal(prerequisites.pairedSession, false);
  assert.equal(prerequisites.independentJudgments, false);
});
