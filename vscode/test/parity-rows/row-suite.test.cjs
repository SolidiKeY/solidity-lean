"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {run, validatePlan} = require('../../parity/row-suite.cjs');
const inventory = {features: [{id: 'feature'}], mechanical: {rows: [{id: 'mechanical'}]}};
const entry = () => ({feature: 'feature', mode: 'injected', probe: async () => ({status: 'missing', reason: 'control', evidence: ['control assertion']})});
test('row suite refuses omitted and foreign inventory rows', () => {
  assert.throws(() => validatePlan(inventory, {feature: entry()}), /every inventory row/);
  assert.throws(() => validatePlan(inventory, {feature: entry(), mechanical: entry(), foreign: entry()}), /every inventory row/);
});
test('row suite preserves execution boundary and requires executable evidence', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  const result = await run(inventory, plan);
  assert.equal(result.results.length, 2);
  assert.equal(result.results[1].mode, 'injected');
  plan.mechanical.probe = async () => ({status: 'unexamined', reason: 'control', evidence: ['control']});
  await assert.rejects(run(inventory, plan), /unexamined/);
  plan.mechanical.probe = async () => ({status: 'pass', reason: 'control', evidence: ['control']});
  await assert.rejects(run(inventory, plan), /requires regression/);
});
test('row suite enforces its wall time budget', async () => {
  await assert.rejects(run(inventory, {feature: entry(), mechanical: entry()}, {budgetMs: 0}), /exceeded/);
});
test('probe output cannot overwrite validated row ownership or boundary', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  plan.mechanical.probe = async () => ({status: 'missing', reason: 'control', evidence: ['control'], id: 'foreign', feature: 'foreign', mode: 'native'});
  const {results} = await run(inventory, plan);
  assert.equal(results[1].id, 'mechanical');
  assert.equal(results[1].feature, 'feature');
  assert.equal(results[1].mode, 'injected');
});
test('passing regression references reject traversal and nonexistent files', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  plan.mechanical.probe = async () => ({status: 'pass', reason: 'control', evidence: ['control']});
  plan.mechanical.regression = 'vscode/test/parity-rows/../foreign.test.cjs';
  await assert.rejects(run(inventory, plan), /requires regression/);
  plan.mechanical.regression = 'vscode/test/parity-rows/absent-control.test.cjs';
  await assert.rejects(run(inventory, plan), /ENOENT/);
});
test('test observer refuses arbitrary commands and paths before execution', async () => {
  const {observeTests} = require('../../parity/row-test-observer.cjs');
  await assert.rejects(observeTests(['../outside.test.cjs']), /Invalid row test/);
});
test('test observation preserves skipped assertions without treating them as passes', () => {
  const {fileEvidence} = require('../../parity/row-test-observer.cjs');
  const result = fileEvidence({assertions: [
    {file: 'x', status: 'pass'}, {file: 'x', status: 'fail'}, {file: 'x', status: 'skip'}, {file: 'other', status: 'pass'}
  ]}, 'x');
  assert.equal(result.passed, 1);
  assert.equal(result.failed, 1);
  assert.equal(result.skipped, 1);
  assert.equal(result.assertions.length, 3);
});
test('committed classification catalog covers the exact restored inventory or digest contract', () => {
  const {checkOffline} = require('../../parity/inventory.cjs');
  const {validateVerification} = require('../../parity/row-audit.cjs');
  const loaded = checkOffline();
  const catalog = validateVerification(loaded.data, loaded.inventory, {execution: true});
  assert.equal(catalog.rows.length, loaded.data.inventory.rows);
  const bad = structuredClone(loaded.data);
  bad.verification.rows[0][2] = 'unexamined';
  assert.throws(() => validateVerification(bad, loaded.inventory, {execution: true}), /unexamined/);
});
test('audit refuses uncited infrastructure and unmatched global failures', () => {
  const {validateObserved} = require('../../parity/row-audit.cjs');
  assert.throws(() => validateObserved(['infrastructure'], {assertions: []}), /no passing assertions/);
  assert.throws(() => validateObserved(['infrastructure'], {assertions: [{file: 'infrastructure', status: 'fail'}]}), /assertion failed/);
  assert.throws(() => validateObserved(['infrastructure'], {assertions: [{file: 'infrastructure', status: 'pass'}, {file: null, status: 'fail'}]}), /assertion failed/);
  assert.doesNotThrow(() => validateObserved(['infrastructure'], {assertions: [{file: 'infrastructure', status: 'pass'}]}));
});
test('executed classifications reject a changed observation or test contract binding', () => {
  const {checkOffline} = require('../../parity/inventory.cjs');
  const {validateVerification, candidateFingerprint} = require('../../parity/row-audit.cjs');
  const {binding} = require('../../parity/row-probes/index.cjs');
  const loaded = checkOffline(), data = structuredClone(loaded.data);
  data.verification.rowProbesComplete = true;
  data.verification.candidateFingerprint = candidateFingerprint();
  data.verification.probeBinding = binding();
  assert.doesNotThrow(() => validateVerification(data, loaded.inventory));
  data.verification.probeBinding = '0'.repeat(64);
  assert.throws(() => validateVerification(data, loaded.inventory), /probe contract changed/);
});
test('fresh execution admission allows old source provenance but never stale inventory evidence', () => {
  const {checkOffline} = require('../../parity/inventory.cjs');
  const {validateVerification} = require('../../parity/row-audit.cjs');
  const loaded = checkOffline();
  for (const field of ['candidateFingerprint', 'probeBinding']) {
    const data = structuredClone(loaded.data);
    data.verification[field] = '0'.repeat(64);
    assert.throws(() => validateVerification(data, loaded.inventory), /changed/);
    assert.doesNotThrow(() => validateVerification(data, loaded.inventory, {execution: true}));
  }
  for (const mutate of [data => {data.verification.stale = true;}, data => {data.verification.inventorySha256 = '0'.repeat(64);}, data => {data.verification.rows.pop();}]) {
    const data = structuredClone(loaded.data); mutate(data);
    assert.throws(() => validateVerification(data, loaded.inventory, {execution: true}), /stale|binding|count/);
  }
});
test('fresh execution refuses classification meaning drift even when status is unchanged', () => {
  const {validateCurrentResults} = require('../../parity/row-audit.cjs');
  const original = [{id: 'row', feature: 'feature', status: 'fail', mode: 'injected', reason: 'original predicate unmet'}];
  assert.doesNotThrow(() => validateCurrentResults(original, original));
  for (const field of ['id', 'feature', 'status', 'mode', 'reason']) {
    const fresh = structuredClone(original); fresh[0][field] = 'changed';
    assert.throws(() => validateCurrentResults(fresh, original), /fresh observations/);
  }
});
test('fresh execution refuses source or observer/test mutation during the run', () => {
  const {validateExecutionBindings} = require('../../parity/row-audit.cjs');
  const before = {candidate: 'source', probe: 'tests'};
  assert.doesNotThrow(() => validateExecutionBindings(before, before));
  assert.throws(() => validateExecutionBindings(before, {...before, candidate: 'different'}), /candidate changed/);
  assert.throws(() => validateExecutionBindings(before, {...before, probe: 'different'}), /contract changed/);
});
