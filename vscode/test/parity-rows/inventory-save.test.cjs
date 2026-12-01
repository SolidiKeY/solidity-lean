"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {tmpdir} = require('node:os');
const {createHash} = require('node:crypto');
const {loadInventory, saveInventory} = require('../../parity/inventory.cjs');
const {validateVerification, candidateFingerprint} = require('../../parity/row-audit.cjs');
function fixture() {
  const dir = fs.mkdtempSync(path.join(tmpdir(), 'row-inventory-save-'));
  const descriptor = path.join(dir, 'descriptor.json');
  const file = path.join(dir, 'tests/editor-parity/inventory/fixture.json');
  const initial = require('../parity-fixture.cjs').inventoryFixture();
  const bytes = JSON.stringify(initial, null, 2) + '\n';
  const digest = createHash('sha256').update(bytes).digest('hex');
  const data = {schemaVersion: 1, kind: 'external-dafny-parity-inventory', inventory: {
    path: 'tests/editor-parity/inventory/fixture.json', bytes: Buffer.byteLength(bytes), sha256: digest, features: 1, mechanicalRows: 1, rows: 2
  }, verification: {schemaVersion: 1, inventorySha256: digest, candidateFingerprint: candidateFingerprint(), rows: [
    {id: initial.features[0].id, feature: initial.features[0].id, mode: 'injected', status: 'fail', reason: 'control', testFiles: ['vscode/test/parity-rows/inventory-save.test.cjs']},
    {id: initial.mechanical.rows[0].id, feature: initial.features[0].id, mode: 'injected', status: 'fail', reason: 'control', testFiles: ['vscode/test/parity-rows/inventory-save.test.cjs']}
  ]}};
  fs.mkdirSync(path.dirname(file), {recursive: true}); fs.writeFileSync(file, bytes); fs.writeFileSync(descriptor, JSON.stringify(data));
  return {dir, descriptor, file, initial, data, cleanup: () => fs.rmSync(dir, {recursive: true, force: true})};
}
test('metadata save remains readable and explicitly invalidates prior verification', () => {
  const f = fixture();
  try {
    assert.doesNotThrow(() => validateVerification(f.data, f.initial));
    f.initial.features[0].assessment.reason += ' updated metadata';
    saveInventory(f.initial, f.descriptor, f.dir);
    assert.deepEqual(loadInventory(f.descriptor, f.dir), f.initial);
    const saved = JSON.parse(fs.readFileSync(f.descriptor));
    assert.equal(saved.verification.stale, true);
    assert.equal(saved.verification.inventorySha256, f.data.inventory.sha256);
    assert.notEqual(saved.inventory.sha256, saved.verification.inventorySha256);
    assert.throws(() => validateVerification(saved, f.initial), /stale after inventory save/);
    fs.appendFileSync(f.file, 'tampered');
    assert.throws(() => loadInventory(f.descriptor, f.dir), /checksum/);
  } finally {f.cleanup();}
});
test('no-op saves preserve valid verification and added rows invalidate without breaking reads', () => {
  const f = fixture();
  try {
    saveInventory(f.initial, f.descriptor, f.dir);
    assert.notEqual(JSON.parse(fs.readFileSync(f.descriptor)).verification.stale, true);
    f.initial.mechanical.rows.push({id: 'injected:new', assessment: {status: 'unexamined'}});
    saveInventory(f.initial, f.descriptor, f.dir);
    assert.deepEqual(loadInventory(f.descriptor, f.dir), f.initial);
    assert.equal(JSON.parse(fs.readFileSync(f.descriptor)).verification.stale, true);
  } finally {f.cleanup();}
});
