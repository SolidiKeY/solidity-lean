/* Squiggles across the five reference lifecycle phases (open, first feedback,
 * verified, proof broken, proof fixed): the exact publishDiagnostics stream VS Code
 * renders as squiggles. Injected compiler and verifier; no kernel proofs, no screenshots. */
'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const {range, server} = require('./fixture.cjs');

const source = 'contract C {\n  function f() public pure returns(uint) { return 1; }\n}';
const squiggles = s => s.published().map(p => ({version: p.version, rows: p.diagnostics.map(d => ({range: d.range, severity: d.severity, source: d.source, message: d.message.split('\n')[0]}))}));

test('open, first feedback, verified, proof broken and proof fixed publish exactly the expected squiggles', async t => {
  const s = server(t, {source});
  // open: the document is accepted; nothing is published before analysis.
  const doc = s.open();
  assert.deepEqual(squiggles(s), []);
  // first feedback: analysis publishes the compiler batch for version 1 (clean source: no squiggle).
  await s.service.analyze(doc);
  assert.deepEqual(squiggles(s), [{version: 1, rows: []}]);
  // verified: every function proved, so the batch stays empty.
  s.state.statuses = {f: 'proved'};
  await s.service.verify(s.uri);
  assert.deepEqual(squiggles(s).at(-1), {version: 1, rows: []});
  // proof broken: edit the return value; the proof fails with one error squiggle on the function.
  s.change(2, [{range: range(1, 49, 1, 50), text: '2'}]);
  assert.deepEqual(squiggles(s).at(-1), {version: 2, rows: []});
  s.state.statuses = {f: 'error'};
  await s.service.verify(s.uri);
  const broken = squiggles(s).at(-1);
  assert.equal(broken.version, 2); assert.equal(broken.rows.length, 1);
  assert.deepEqual(broken.rows[0].range, range(1, 11, 1, 14)); assert.equal(broken.rows[0].severity, 1); assert.equal(broken.rows[0].source, 'Solidity Lean');
  assert.match(broken.rows[0].message, /^C\.f\(\): error/);
  // While the user edits, the failure stays visible as an outdated warning at its moved location.
  s.change(3, [{range: range(1, 49, 1, 50), text: '1'}]);
  assert.deepEqual(squiggles(s).at(-1).rows.map(r => [r.range, r.severity, r.message.startsWith('Outdated: ')]), [[range(1, 11, 1, 14), 2, true]]);
  // proof fixed: the repaired buffer proves and the squiggle disappears.
  s.state.statuses = {f: 'proved'};
  await s.service.verify(s.uri);
  assert.deepEqual(squiggles(s).at(-1), {version: 3, rows: []});
  // Every published batch names the document version it was computed for, in order.
  const versions = squiggles(s).map(b => b.version);
  assert.deepEqual(versions, [...versions].sort((a, b) => a - b));
});

test('compiler squiggles keep severity, code and solc source next to proof squiggles', async t => {
  const s = server(t, {source});
  s.state.compilerDiagnostics = [
    {severity: 'warning', errorCode: '2018', message: 'Function state mutability can be restricted to pure', formattedMessage: 'Warning: Function state mutability can be restricted to pure', sourceLocation: {start: 15, end: 66}},
    {severity: 'info', errorCode: '0', message: 'ignored'}
  ];
  const doc = s.open(); await s.service.analyze(doc);
  s.state.statuses = {f: 'pending'}; await s.service.verify(s.uri);
  const rows = s.published().at(-1).diagnostics;
  assert.deepEqual(rows.map(d => [d.source, d.severity, d.code]), [['solc', 2, '2018'], ['Solidity Lean', 2, 'pending']]);
  assert.deepEqual(rows[0].range, range(1, 2, 1, 53));
});
