"use strict";
// Row probes are explicit executable contracts, never inferred from file presence.
const assert = require('node:assert/strict');
const {performance} = require('node:perf_hooks');
const fs = require('node:fs');
const path = require('node:path');
const root = path.resolve(__dirname, '../..');
const statuses = new Set(['pass', 'fail', 'missing', 'notApplicable']);
function rows(inventory) {
  const result = [...inventory.features, ...inventory.mechanical.rows];
  assert.equal(new Set(result.map(row => row.id)).size, result.length, 'duplicate inventory IDs');
  return result;
}
function validatePlan(inventory, plan) {
  const expected = new Set(rows(inventory).map(row => row.id));
  assert.deepEqual(Object.keys(plan).sort(), [...expected].sort(), 'plan must cover every inventory row exactly');
  for (const [id, entry] of Object.entries(plan)) {
    assert.ok(typeof entry.feature === 'string' && inventory.features.some(row => row.id === entry.feature), id + ': unknown parent feature');
    assert.ok(['offline', 'injected', 'native'].includes(entry.mode), id + ': explicit execution boundary required');
    assert.ok(typeof entry.probe === 'function', id + ': executable probe required');
  }
}
async function run(inventory, plan, {budgetMs = 180000} = {}) {
  validatePlan(inventory, plan);
  const started = performance.now(), results = [];
  for (const row of rows(inventory)) {
    const entry = plan[row.id];
    const observed = await entry.probe(row);
    assert.ok(statuses.has(observed.status), row.id + ': invalid or unexamined result');
    assert.ok(typeof observed.reason === 'string' && observed.reason.trim(), row.id + ': explanation required');
    assert.ok(Array.isArray(observed.evidence) && observed.evidence.length > 0, row.id + ': evidence required');
    if (observed.status === 'pass') {
      assert.ok(typeof entry.regression === 'string' && /^vscode\/test\/parity-rows\/[A-Za-z0-9_-]+\.test\.cjs$/.test(entry.regression), row.id + ': passing row requires regression');
      const file = path.join(root, entry.regression);
      assert.ok(fs.statSync(file).isFile() && fs.realpathSync(file) === file, row.id + ': regression must be a regular in-scope file');
    }
    results.push({...observed, id: row.id, feature: entry.feature, mode: entry.mode});
  }
  const elapsedMs = performance.now() - started;
  assert.ok(elapsedMs < budgetMs, `offline row suite exceeded ${budgetMs}ms: ${elapsedMs}ms`);
  return {results, elapsedMs};
}
module.exports = {rows, validatePlan, run};
