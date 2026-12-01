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
  return hash(JSON.stringify([...walk('vscode/src'), ...walk('vscode/syntaxes'), ...walk('vscode/media'), 'vscode/package.json', 'vscode/language-configuration.json'].sort().map(file => [file, hash(fs.readFileSync(path.join(root, file)))])));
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
function validateVerification(data, inventory, {record = false, execution = false} = {}) {
  const v = expandVerification(data.verification);
  assert.equal(v?.schemaVersion, 1, 'row classifications required');
  if (!record) assert.ok(v.stale !== true, 'verification is stale after inventory save: rerun row probes');
  if (!record) assert.equal(v.inventorySha256, data.inventory.sha256, 'classification payload binding changed');
  // Execution admission is not reuse of an old receipt: audit() must still run
  // every current probe and validate both live bindings plus classification meaning.
  if (!record && !execution) assert.equal(v.candidateFingerprint, candidateFingerprint(), 'candidate changed: rerun and review row classifications');
  if (!record && !execution && v.rowProbesComplete) assert.equal(v.probeBinding, require('./row-probes/index.cjs').binding(), 'executable probe contract changed: rerun row probes');
  assert.equal(v.rows.length, data.inventory.rows, 'classification count mismatch');
  assert.equal(new Set(v.rows.map(row => row.id)).size, v.rows.length, 'duplicate classifications');
  const features = new Set(v.rows.filter(row => row.id === row.feature).map(row => row.id));
  assert.equal(features.size, data.inventory.features, 'parent capability count mismatch');
  if (inventory) assert.deepEqual(v.rows.map(row => row.id), rows(inventory).map(row => row.id), 'ordered inventory coverage changed');
  for (const row of v.rows) {
    assert.ok(features.has(row.feature), row.id + ': missing parent');
    assert.ok(['pass', 'fail', 'missing', 'notApplicable'].includes(row.status), row.id + ': unexamined classification');
    assert.ok(['offline', 'injected', 'native'].includes(row.mode), row.id + ': missing execution boundary');
    assert.ok(row.reason?.trim() && Array.isArray(row.testFiles), row.id + ': explanation/controls required');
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
function assertionFiles(evidence) {
  const files = new Set();
  const visit = value => {
    if (!value || typeof value !== 'object') return;
    if (typeof value.file === 'string' && typeof value.name === 'string' && value.file.startsWith('vscode/test/')) files.add(value.file);
    for (const item of Object.values(value)) visit(item);
  };
  visit(evidence); return [...files].sort();
}
function recordCatalog(data, report, fingerprint, probeBinding) {
  const previous = expandVerification(data.verification);
  const previousById = new Map(previous.rows.map(row => [row.id, row]));
  const reasons = [], testSets = [], evidenceSets = [];
  const intern = (values, value) => {let index = values.findIndex(item => JSON.stringify(item) === JSON.stringify(value)); if (index < 0) {index = values.length; values.push(value);} return index;};
  const catalogRows = report.results.map(result => {
    const old = previousById.get(result.id);
    return [result.id, result.feature, result.status, result.mode, intern(reasons, result.reason), intern(testSets, assertionFiles(result.evidence)), intern(evidenceSets, ['vscode/parity/row-probes/index.cjs', 'vscode/parity/row-context.cjs']), old.originalStatus, old.boundedControlCandidate];
  });
  const verification = {...data.verification, schemaVersion: 1, inventorySha256: data.inventory.sha256, candidateFingerprint: fingerprint, probeBinding,
    contract: 'Executed per-row observations with exact predicates and assertion bindings; native/paired/full original judgment gaps remain explicit nonpasses. Historical payload assessments stay unchanged.',
    rowProbesComplete: true, executionStatus: 'executed-row-probes', definitions: {reasons, testSets, evidenceSets}, rows: catalogRows};
  delete verification.stale;
  return {...data, verification};
}
function validateCurrentResults(results, catalog) {
  const meaning = row => [row.id, row.feature, row.status, row.mode, row.reason];
  assert.deepEqual(results.map(meaning), catalog.map(meaning), 'recorded classifications differ from fresh observations (id/feature/status/mode/reason)');
}
function validateExecutionBindings(before, after) {
  assert.equal(after.candidate, before.candidate, 'candidate changed during row observation');
  assert.equal(after.probe, before.probe, 'probe/test contract changed during row observation');
}
async function audit({budgetMs = 180000, record = false} = {}) {
  const started = performance.now(), fingerprint = candidateFingerprint();
  const loaded = require('./inventory.cjs').checkOffline();
  const v = validateVerification(loaded.data, loaded.inventory, {record, execution: true});
  const probes = require('./row-probes/index.cjs');
  const probeBinding = probes.binding();
  const recordedBindingsMatch = v.candidateFingerprint === fingerprint && v.probeBinding === probeBinding;
  const inventory = loaded.inventory || probes.fromCatalog(v);
  probes.validateRows(inventory);
  const nested = fs.readdirSync(path.join(root, 'vscode/test/parity-rows')).filter(name => name.endsWith('.test.cjs')).map(name => 'vscode/test/parity-rows/' + name);
  const files = [...new Set([...probes.files, ...nested])];
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(new Error('offline audit exceeded wall time budget')), budgetMs);
  try {
    const observed = await observeTests(files, {signal: controller.signal});
    validateObserved(files, observed);
    const ctx = await require('./row-context.cjs').createContext(observed, {signal: controller.signal});
    const catalogById = new Map(v.rows.map(row => [row.id, row]));
    const results = new Map();
    // Execute mechanical observations before capability aggregation. These are live
    // probe results; none comes from the catalog's previously recorded verdict.
    for (const row of inventory.mechanical.rows) {
      const result = await probes.probe(row, ctx);
      results.set(row.id, result);
      ctx.constituents.set(row.id, {...result, id: row.id, feature: catalogById.get(row.id).feature});
    }
    for (const row of inventory.features) results.set(row.id, await probes.probe(row, ctx));
    const plan = Object.fromEntries(v.rows.map(entry => [entry.id, {...entry, mode: results.get(entry.id).mode, probe: async () => results.get(entry.id)}]));
    const report = await run(inventory, plan, {budgetMs});
    assert.deepEqual(ctx.missingAssertions, [], 'an exact row assertion binding was not executed');
    validateExecutionBindings({candidate: fingerprint, probe: probeBinding}, {candidate: candidateFingerprint(), probe: probes.binding()});
    const elapsedMs = performance.now() - started;
    assert.ok(elapsedMs < budgetMs && !controller.signal.aborted, 'complete offline audit exceeded wall time budget');
    const updated = recordCatalog(loaded.data, report, fingerprint, probeBinding);
    if (record) {
      const bytes = JSON.stringify(updated, null, 2) + '\n';
      assert.ok(Buffer.byteLength(bytes) <= 204800, 'classification catalog exceeds unchanged 200KB file limit');
      const file = path.join(root, 'docs/dafny-editor-features.json'), temp = file + '.row-audit.tmp';
      fs.writeFileSync(temp, bytes); fs.renameSync(temp, file);
    } else if (v.rowProbesComplete) {
      validateCurrentResults(report.results, v.rows);
    }
    return {...report, elapsedMs, controlsElapsedMs: observed.elapsedMs, inputMode: loaded.mode,
      counts: Object.fromEntries(['pass', 'fail', 'missing', 'notApplicable'].map(status => [status, report.results.filter(row => row.status === status).length])),
      fullParityEstablished: false, rowProbesComplete: true, executionStatus: 'executed-row-probes', nativePrerequisites: ctx.nativePrerequisites, runtime: ctx.runtime, registrations: ctx.registrations, candidateFingerprint: fingerprint, probeBinding, recordedBindingsMatch, freshExecutionValid: true, catalogRecorded: record};
  } finally {clearTimeout(timer);}
}
async function main(args = process.argv.slice(2)) {
  assert.ok(args[0] === '--check', 'Use --check [--record] [--output ABSOLUTE_PRIVATE_PATH]');
  const report = await audit({record: args.includes('--record')});
  const index = args.indexOf('--output');
  if (index >= 0) {
    const output = args[index + 1];
    assert.ok(path.isAbsolute(output) && !path.resolve(output).startsWith(root + path.sep), 'run evidence must stay outside the code checkout');
    fs.writeFileSync(output, JSON.stringify(report, null, 2) + '\n');
  }
  console.log(JSON.stringify({rows: report.results.length, counts: report.counts, elapsedMs: report.elapsedMs, inputMode: report.inputMode, fullParityEstablished: false, rowProbesComplete: report.rowProbesComplete, freshExecutionValid: report.freshExecutionValid, recordedBindingsMatch: report.recordedBindingsMatch}));
}
module.exports = {expandVerification, candidateFingerprint, validateVerification, validateObserved, validateCurrentResults, validateExecutionBindings, recordCatalog, audit, main};
if (require.main === module) main().catch(error => {console.error(error.stack); process.exitCode = 1;});
