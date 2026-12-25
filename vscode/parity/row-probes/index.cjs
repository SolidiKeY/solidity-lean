"use strict";
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const groups = ['contributions', 'mechanical', 'scenarios', 'capabilities'].map(name => ({name, ...require('./' + name + '.cjs')}));
const entries = groups.flatMap(group => group.specs.map(spec => ({group, spec})));
const byId = new Map(entries.map(entry => [entry.spec.id, entry]));
assert.equal(byId.size, entries.length, 'duplicate executable row spec');
const specs = entries.map(({spec}) => ({id: spec.id, kind: spec.kind, detail: spec.detail}));
const files = [...new Set(groups.flatMap(group => group.files || group.specs.flatMap(spec => (spec.assertions || []).map(binding => binding.file))).concat(groups.flatMap(group => [...group.featureBindings.values()].flat().map(binding => binding.file))))].sort();
function validateRows(inventory) {
  const all = [...inventory.features, ...inventory.mechanical.rows];
  assert.deepEqual(all.map(row => row.id).sort(), specs.map(row => row.id).sort(), 'executable row coverage mismatch');
  for (const row of all) {
    const spec = byId.get(row.id).spec;
    assert.equal(row.kind, spec.kind, row.id + ': original kind changed');
    assert.deepEqual(row.detail, spec.detail, row.id + ': original predicate changed');
  }
}
function fromCatalog(catalog) {
  const featureIds = new Set(catalog.rows.filter(row => row.id === row.feature).map(row => row.id));
  const all = catalog.rows.map(row => {
    const spec = byId.get(row.id)?.spec;
    assert.ok(spec, row.id + ': no executable probe');
    return {id: spec.id, kind: spec.kind, detail: spec.detail};
  });
  return {features: all.filter(row => featureIds.has(row.id)), mechanical: {rows: all.filter(row => !featureIds.has(row.id))}};
}
function binding() {
  const root = path.resolve(__dirname, '../../..');
  const walk = (dir, accepted) => fs.readdirSync(path.join(root, dir), {withFileTypes: true}).flatMap(item => item.isDirectory() ? walk(dir + '/' + item.name, accepted) : accepted.test(item.name) ? [dir + '/' + item.name] : []);
  // Bind observation infrastructure, imported harness helpers, test bodies and test
  // helpers. No current-source claim survives changing executable test semantics.
  const contract = [...walk('vscode/parity', /\.(?:cjs|js|py|json|lean)$/), ...walk('vscode/test', /\.cjs$/)];
  return createHash('sha256').update(JSON.stringify(contract.sort().map(file => [file, createHash('sha256').update(fs.readFileSync(path.join(root, file))).digest('hex')]))).digest('hex');
}

async function probe(row, ctx) {
  const entry = byId.get(row.id);
  assert.ok(entry, row.id + ': unknown executable row');
  assert.equal(row.kind, entry.spec.kind);
  assert.deepEqual(row.detail, entry.spec.detail);
  const result = await (entry.spec.probe ? entry.spec.probe(row, ctx) : entry.group.probe(row, ctx));
  assert.equal(result.observationComplete, true, row.id + ': probe did not finish its observation');
  assert.ok(Array.isArray(result.unmet), row.id + ': explicit unmet predicate list required');
  assert.ok(Array.isArray(result.evidence) && result.evidence.length, row.id + ': actual observation evidence required');
  return result;
}
module.exports = {groups, specs, files, validateRows, fromCatalog, binding, probe};
