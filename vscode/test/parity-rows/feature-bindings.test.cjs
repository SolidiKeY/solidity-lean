"use strict";
// Controls for the feature test bindings of vscode/parity/row-probes: they are admitted files, they come on top of
// the original bindings, and one that did not pass leaves its row unsatisfied.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');
const registry = require('../../parity/row-probes/index.cjs');
const {bindFeatures} = require('../../parity/row-probes/feature-bindings.cjs');
const {observeTests} = require('../../parity/row-test-observer.cjs');
const {requireAssertion, source} = require('../../parity/row-context.cjs');
const root = path.resolve(__dirname, '../../..');
const walk = dir => fs.readdirSync(path.join(root, dir), {withFileTypes: true}).flatMap(item => item.isDirectory() ? walk(dir + '/' + item.name) : item.name.endsWith('.cjs') ? [dir + '/' + item.name] : []);
const groups = Object.fromEntries(registry.groups.map(group => [group.name, group]));
const bound = registry.groups.flatMap(group => [...group.featureBindings].map(([id, bindings]) => ({group, spec: group.specs.find(spec => spec.id === id), bindings})));
// The bindings each group had before feature tests were added: rows, bindings and SHA-256 of [[row ID, [[file, name], ...]], ...].
const originals = {
  contributions: {of: spec => groups.contributions.contracts[spec.id].assertions, rows: 42, bindings: 38, sha256: '0c0b215c5ff2db7e28c6bedd17346300cdc3d98165190e9a45eb550e5d6492aa'},
  mechanical: {of: spec => spec.bindings, rows: 123, bindings: 206, sha256: 'c3b478323b32423594c9734ac28958b3ad08aa28ab4038e5ac653963c44a8402'},
  scenarios: {of: spec => spec.controlAssertions, rows: 233, bindings: 337, sha256: '500930284b37a9a29c9a087deb1a6e3e1b4a850dc4cf17606ef0ddf7068f17c1'},
  capabilities: {of: spec => spec.assertions || [], rows: 93, bindings: 57, sha256: '8c1d3533cafdc9541c6e8ac845f078eed9f3f56a42151a7e824920e62be6c6b7'},
};
const original = (group, spec) => originals[group.name].of(spec).map(({file, name}) => ({file, name}));
function context(lookup) {
  return {source, manifest: JSON.parse(source('vscode/package.json')), sourceFiles: walk('vscode/src'), capabilities: {}, constituents: new Map(),
    nativePrerequisites: {checks: [], pairedSession: false, independentJudgments: false, mode: 'offline'}, requireAssertion: lookup};
}
const row = spec => ({id: spec.id, kind: spec.kind, detail: spec.detail});
const names = (item, binding) => item.includes(binding.file) && item.includes(binding.name);

test('every bound feature file exists, is admitted by the observer and is observed by the audit', async () => {
  const files = [...new Set(bound.flatMap(item => item.bindings.map(binding => binding.file)))];
  assert.ok(files.length > 0);
  for (const file of files) assert.ok(registry.files.includes(file), file);
  // The observer checks every path, in sorted order, before it starts one: reaching the last, refused path admits the others.
  const last = 'vscode/test/~.test.cjs';
  assert.ok(files.every(file => file < last));
  await assert.rejects(observeTests([...files, last]), {message: 'Invalid row test file: ' + last});
});
test('every original binding is still present and still looked up', async () => {
  for (const group of registry.groups) {
    const expected = originals[group.name];
    const rows = group.specs.map(spec => [spec.id, original(group, spec).map(({file, name}) => [file, name])]);
    assert.equal(rows.length, expected.rows, group.name);
    assert.equal(rows.flatMap(item => item[1]).length, expected.bindings, group.name);
    assert.equal(createHash('sha256').update(JSON.stringify(rows)).digest('hex'), expected.sha256, group.name + ': an original binding changed');
  }
  for (const {group, spec, bindings} of bound) {
    const asked = [];
    await registry.probe(row(spec), context((file, name) => {asked.push({file, name}); return {file, name, status: 'pass'};}));
    assert.deepEqual(asked, [...original(group, spec), ...bindings.map(({file, name}) => ({file, name}))], spec.id);
  }
});
for (const status of ['missing', 'fail', 'skip']) {
  test('a feature binding whose assertion is ' + status + ' is not counted as satisfied', async () => {
    for (const {spec, bindings} of bound) {
      const green = await registry.probe(row(spec), context((file, name) => ({file, name, status: 'pass'})));
      const red = await registry.probe(row(spec), context((file, name) => ({file, name, status: bindings.some(item => item.file === file && item.name === name) ? status : 'pass'})));
      assert.notEqual(green.status, 'pass', spec.id);
      assert.notEqual(red.status, 'pass', spec.id);
      for (const binding of bindings) {
        assert.ok(!green.unmet.some(item => names(item, binding)), spec.id + ': ' + binding.name);
        assert.ok(red.unmet.some(item => names(item, binding)), spec.id + ': ' + binding.name);
      }
    }
  });
}
test('a renamed or duplicated feature test is missing to the audit lookup', () => {
  const {file, name} = bound[0].bindings[0];
  const observed = assertions => ({assertions});
  assert.equal(requireAssertion(observed([{file, name, status: 'pass'}]), file, name).status, 'pass');
  assert.equal(requireAssertion(observed([{file, name: name + ' ', status: 'pass'}]), file, name).status, 'missing');
  assert.equal(requireAssertion(observed([{file, name, status: 'pass'}, {file, name, status: 'pass'}]), file, name).status, 'missing');
});
test('a feature table refuses an unknown row, a repeated row and a file outside the feature tests', () => {
  const specs = [{id: 'row'}], file = 'vscode/test/features/gutter/gutter.test.cjs';
  assert.deepEqual([...bindFeatures(specs, {[file]: {name: ['row']}})], [['row', [{file, name: 'name'}]]]);
  assert.throws(() => bindFeatures(specs, {[file]: {name: ['other']}}), /no such row/);
  assert.throws(() => bindFeatures(specs, {[file]: {name: ['row', 'row']}}), /distinct/);
  assert.throws(() => bindFeatures(specs, {'vscode/test/controller.test.cjs': {name: ['row']}}), /not a feature test file/);
});
