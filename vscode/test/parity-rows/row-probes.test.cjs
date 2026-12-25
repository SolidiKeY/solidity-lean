"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const registry = require('../../parity/row-probes/index.cjs');
const contributions = require('../../parity/row-probes/contributions.cjs');
const mechanical = require('../../parity/row-probes/mechanical.cjs');
const {source} = require('../../parity/row-context.cjs');
function context(manifest = JSON.parse(source('vscode/package.json'))) {
  return {manifest, source: file => file === 'vscode/package.json' ? JSON.stringify(manifest) : source(file),
    requireAssertion: (file, name) => ({file, name, status: 'pass', boundary: 'synthetic mutation control'}),
    nativePrerequisites: {checks: [], pairedSession: false, independentJudgments: false, mode: 'offline'},
    registrations: {commands: [], providers: [], events: [], decorations: [], statusBars: [], outputChannels: [], scope: 'synthetic mutation control'}};
}
test('all executable row fixtures cover original IDs and reject changed predicates', async () => {
  const {checkOffline} = require('../../parity/inventory.cjs');
  const {expandVerification} = require('../../parity/row-audit.cjs');
  const loaded = checkOffline();
  const inventory = loaded.inventory || registry.fromCatalog(expandVerification(loaded.data.verification));
  registry.validateRows(inventory);
  const changed = structuredClone(registry.specs[0]); changed.detail = {forged: true};
  await assert.rejects(registry.probe(changed, context()), /deep-equal/);
});
test('contribution absence changes to a concrete comparison when interface is introduced', async () => {
  const row = contributions.specs.find(row => row.id.includes('properties/dafny.verificationCachingPolicy'));
  assert.ok(row);
  const ctx = context();
  const before = await contributions.probe(row, ctx);
  assert.equal(before.status, 'missing');
  const sections = ctx.manifest.contributes.configuration;
  const section = Array.isArray(sections) ? sections[0] : sections;
  section.properties['solidityLean.verificationCachingPolicy'] = structuredClone(row.detail.value);
  const after = await contributions.probe(row, ctx);
  assert.equal(after.status, 'fail');
  assert.ok(after.evidence.some(item => item.kind === 'contribution-comparison' && item.candidate.present));
  assert.ok(after.unmet.length > 0, 'synthetic equality never establishes full native admission');
});
test('capability probe compares actual values rather than replaying a catalog verdict', async () => {
  const row = mechanical.specs.find(row => row.id === 'capability:/textDocumentSync/change');
  const ctx = {...context(), capabilities: {textDocumentSync: {change: 2}}};
  const equal = await mechanical.probe(row, ctx);
  ctx.capabilities.textDocumentSync.change = 1;
  const changed = await mechanical.probe(row, ctx);
  assert.equal(equal.evidence[0].equal, true);
  assert.equal(changed.evidence[0].equal, false);
  assert.equal(changed.status, 'fail');
});
test('coherent fabricated native receipts cannot promote a scenario', async () => {
  const scenarios = require('../../parity/row-probes/scenarios.cjs');
  const row = scenarios.specs[0], ctx = context();
  ctx.nativePrerequisites = {checks: [], pairedSession: true, independentJudgments: true};
  ctx.originalGate = {rows: [{id: row.id, status: 'passed', judges: [{verdict: 'yes'}, {verdict: 'yes'}]}]};
  ctx.observed = {scenarioPredicates: row.expectedPredicates.map(item => ({rowId: row.id, predicateId: item.id, status: 'pass', evidence: ['fabricated']}))};
  const result = await scenarios.probe(row, ctx);
  assert.equal(result.status, 'fail');
  assert.ok(result.unmet.some(item => item.includes('Untested full-row predicate')));
});

test('capability boundary retains injected and native constituent provenance', async () => {
  const capabilities = require('../../parity/row-probes/capabilities.cjs');
  const spec = capabilities.specs.find(item => !(item.assertions || []).length && !capabilities.featureBindings.has(item.id));
  const row = {id: spec.id, kind: spec.kind, detail: spec.detail};
  const ctx = {...context(), sourceFiles: ['vscode/src/lsp-server.cjs'], constituents: new Map()};
  assert.equal((await capabilities.probe(spec, row, ctx)).mode, 'injected');
  delete ctx.registrations;
  assert.equal((await capabilities.probe(spec, row, ctx)).mode, 'offline');
  ctx.constituents.set('child', {id: 'child', feature: row.id, status: 'fail', mode: 'native'});
  assert.equal((await capabilities.probe(spec, row, ctx)).mode, 'native');
  ctx.constituents.set('injected', {id: 'injected', feature: row.id, status: 'fail', mode: 'injected'});
  const result = await capabilities.probe(spec, row, ctx);
  assert.equal(result.mode, 'injected');
  assert.deepEqual(result.evidence.find(item => item.observation === 'constituent-results').rows.map(item => item.mode), ['native', 'injected']);
  assert.notEqual(result.status, 'pass');
});
