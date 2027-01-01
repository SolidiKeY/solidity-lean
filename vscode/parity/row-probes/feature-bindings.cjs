"use strict";
// Additional assertion bindings of rows to the tests under vscode/test/features. They are observed beside a row's
// original bindings: they never replace one, and a binding that did not pass is one more unmet reason of the row.
// Bind a test only to a row whose named state, transition, call or failure its assertions observe; a visual phase is
// the one phase-capture.cjs defines, reached by host.cjs's steps (proof-broken and proof-fixed edit a settled document).
// A unit test over hand-built final state or a neighbouring guard is no such test.
const assert = require('node:assert/strict');
/**
 * @param specs the group's row specs
 * @param table {feature test file: {exact test name: [row ID, ...]}}
 * @returns Map from row ID to its [{file, name}, ...]
 */
function bindFeatures(specs, table) {
  const ids = new Set(specs.map(spec => spec.id)), rows = new Map();
  for (const [file, tests] of Object.entries(table)) {
    assert.match(file, /^vscode\/test\/features\//, 'not a feature test file');
    for (const [name, bound] of Object.entries(tests)) {
      assert.ok(bound.length > 0 && new Set(bound).size === bound.length, name + ': rows must be nonempty and distinct');
      for (const id of bound) {
        assert.ok(ids.has(id), id + ': no such row in this group');
        if (!rows.has(id)) rows.set(id, []);
        rows.get(id).push(Object.freeze({file, name}));
      }
    }
  }
  return rows;
}
module.exports = {bindFeatures};
