#!/usr/bin/env node
"use strict";
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {performance} = require('node:perf_hooks');
const {rows, run} = require('./row-suite.cjs');
const {observeTests, fileEvidence} = require('./row-test-observer.cjs');
const root = path.resolve(__dirname, '../..');
const hash = value => createHash('sha256').update(value).digest('hex');
function candidateFingerprint() {
  const walk = dir => fs.readdirSync(path.join(root, dir), {withFileTypes: true}).flatMap(item => item.isDirectory() ? walk(dir + '/' + item.name) : [dir + '/' + item.name]);
  return hash(JSON.stringify([...walk('vscode/src'), 'vscode/package.json', 'vscode/language-configuration.json'].sort().map(file => [file, hash(fs.readFileSync(path.join(root, file)))])));
}
function expandVerification(v) {
  if (!v?.columns) return v;
  assert.deepEqual(v.columns, ['id', 'feature', 'status', 'mode', 'reasonIndex', 'testSetIndex', 'evidenceSetIndex', 'originalStatus', 'boundedControlCandidate'], 'invalid catalog columns');
  return {...v, rows: v.rows.map(row => {
    assert.ok(Array.isArray(row) && row.length === 9, 'invalid compact row');
    const [id, feature, status, mode, reasonIndex, testSetIndex, evidenceSetIndex, originalStatus, boundedControlCandidate] = row;
    for (const [index, values] of [[reasonIndex, v.definitions.reasons], [testSetIndex, v.definitions.testSets], [evidenceSetIndex, v.definitions.evidenceSets]]) assert.ok(Number.isInteger(index) && index >= 0 && index < values.length, 'invalid catalog reference');
    return {id, feature, status, mode, reason: v.definitions.reasons[reasonIndex], testFiles: v.definitions.testSets[testSetIndex], evidence: v.definitions.evidenceSets[evidenceSetIndex], originalStatus, boundedControlCandidate};
  })};
}
function validateVerification(data, inventory) {
  const v = expandVerification(data.verification);
  assert.equal(v?.schemaVersion, 1, 'row classifications required');
  assert.ok(v.stale !== true, 'verification is stale after inventory save: rerun row probes');
  assert.equal(v.inventorySha256, data.inventory.sha256, 'classification payload binding changed');
  assert.equal(v.candidateFingerprint, candidateFingerprint(), 'candidate changed: rerun and review row classifications');
  assert.equal(v.rows.length, data.inventory.rows, 'classification count mismatch');
  assert.equal(new Set(v.rows.map(row => row.id)).size, v.rows.length, 'duplicate classifications');
  const features = new Set(v.rows.filter(row => row.id === row.feature).map(row => row.id));
  assert.equal(features.size, data.inventory.features, 'parent capability count mismatch');
  if (inventory) assert.deepEqual(v.rows.map(row => row.id), rows(inventory).map(row => row.id), 'ordered inventory coverage changed');
  for (const row of v.rows) {
    assert.ok(features.has(row.feature), row.id + ': missing parent');
    assert.ok(['pass', 'fail', 'missing', 'notApplicable'].includes(row.status), row.id + ': unexamined classification');
    assert.ok(['offline', 'injected', 'native'].includes(row.mode), row.id + ': missing execution boundary');
    assert.ok(row.reason?.trim() && row.testFiles?.length, row.id + ': explanation/controls required');
    if (row.status === 'pass') throw Error(row.id + ': full original parity admission/judgments not yet supported by this audit');
    if (row.status === 'notApplicable') assert.ok(/^callsite:src\/test\//.test(row.id), 'N/A may only exclude upstream test scaffolding');
  }
  return v;
}
function validateObserved(files, observed) {
  assert.ok(!observed.assertions.some(item => item.status === 'fail'), 'a shared test assertion failed');
  for (const file of files) {
    const control = fileEvidence(observed, file);
    assert.ok(control.passed > 0 && control.failed === 0, file + ': shared suite failed or had no passing assertions');
  }
}
async function audit({budgetMs = 180000} = {}) {
  const started = performance.now();
  const {checkOffline} = require('./inventory.cjs');
  const loaded = checkOffline();
  const v = validateVerification(loaded.data, loaded.inventory);
  // Digest-only CI uses the committed ordered catalog, bound to the exact raw payload.
  // It never claims full source/discovery/native validation when the H44 bundle is absent.
  const inventory = loaded.inventory || {features: v.rows.filter(row => row.id === row.feature), mechanical: {rows: v.rows.filter(row => row.id !== row.feature)}};
  const nested = fs.readdirSync(path.join(root, 'vscode/test/parity-rows')).filter(name => name.endsWith('.test.cjs')).map(name => 'vscode/test/parity-rows/' + name);
  const files = [...new Set([...v.rows.flatMap(row => row.testFiles), ...nested])];
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(new Error('offline audit exceeded wall time budget')), budgetMs);
  try {
    const observed = await observeTests(files, {signal: controller.signal});
    validateObserved(files, observed);
    const plan = Object.fromEntries(v.rows.map(entry => [entry.id, {...entry, probe: async () => {
      const controls = entry.testFiles.map(file => fileEvidence(observed, file));
      assert.ok(controls.every(file => file.passed > 0 && file.failed === 0), entry.id + ': control suite failed or produced no passing assertions');
      return {status: entry.status, reason: entry.reason, evidence: controls, skippedControls: controls.reduce((sum, file) => sum + file.skipped, 0)};
    }}]));
    const report = await run(inventory, plan, {budgetMs});
    const elapsedMs = performance.now() - started;
    assert.ok(elapsedMs < budgetMs, 'complete offline audit exceeded wall time budget');
    assert.ok(!controller.signal.aborted, 'offline audit aborted');
    return {...report, elapsedMs, controlsElapsedMs: observed.elapsedMs, inputMode: loaded.mode,
      counts: Object.fromEntries(['pass', 'fail', 'missing', 'notApplicable'].map(status => [status, report.results.filter(row => row.status === status).length])),
      fullParityEstablished: false, rowProbesComplete: false, executionStatus: 'reviewed-catalog-related-controls-only'};
  } finally { clearTimeout(timer); }
}
async function main(args = process.argv.slice(2)) {
  assert.ok(args[0] === '--check', 'Use --check [--output ABSOLUTE_PRIVATE_PATH]');
  const report = await audit();
  const index = args.indexOf('--output');
  if (index >= 0) {
    const output = args[index + 1];
    assert.ok(path.isAbsolute(output) && !path.resolve(output).startsWith(root + path.sep), 'run evidence must stay outside the code checkout');
    fs.writeFileSync(output, JSON.stringify(report, null, 2) + '\n');
  }
  console.log(JSON.stringify({rows: report.results.length, counts: report.counts, elapsedMs: report.elapsedMs, inputMode: report.inputMode, fullParityEstablished: false, rowProbesComplete: false}));
}
module.exports = {expandVerification, candidateFingerprint, validateVerification, validateObserved, audit, main};
if (require.main === module) main().catch(error => {console.error(error.stack); process.exitCode = 1;});
