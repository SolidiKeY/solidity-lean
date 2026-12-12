/* Parse, resolution and verification diagnostics: one per-document stream, each
 * row classifiable by phase, and a later phase never hides an earlier failure. */
'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const {diagnosticPhase} = require('../../../src/diagnostic-state.cjs');
const {range, server} = require('./fixture.cjs');

test('diagnosticPhase names the phase from solc kinds and verifier ownership', () => {
  const solc = message => ({source: 'solc', message});
  assert.equal(diagnosticPhase(solc('ParserError: Expected \';\'')), 'parse');
  assert.equal(diagnosticPhase(solc('SyntaxError: No visibility specified')), 'parse');
  assert.equal(diagnosticPhase(solc('DocstringParsingError: bad tag')), 'parse');
  assert.equal(diagnosticPhase(solc('Outdated: ParserError: Expected')), 'parse');
  assert.equal(diagnosticPhase(solc('DeclarationError: Undeclared identifier')), 'resolution');
  assert.equal(diagnosticPhase(solc('TypeError: Type uint256 is not implicitly convertible')), 'resolution');
  assert.equal(diagnosticPhase(solc('Warning: Unused local variable')), 'resolution');
  assert.equal(diagnosticPhase(solc('unprefixed compiler failure')), 'resolution');
  assert.equal(diagnosticPhase({source: 'Solidity Lean', message: 'C.f(): pending'}), 'verification');
  assert.equal(diagnosticPhase({source: 'other', message: 'ParserError: x'}), null);
  assert.equal(diagnosticPhase(null), null);
});

test('a parse failure, then a resolution failure, then a verification failure each reach the document stream', async t => {
  const source = 'contract C { function f() public pure returns(uint) { return 1; } }';
  const s = server(t, {source});
  const phases = () => s.published().at(-1).diagnostics.map(diagnosticPhase);
  // Parse: the compiler rejects the text; the failure is published, with no stale proof rows.
  s.state.compilerDiagnostics = [{severity: 'error', errorCode: '2314', message: "Expected ';'", formattedMessage: "ParserError: Expected ';'", sourceLocation: {start: 54, end: 60}}];
  const doc = s.open(); await s.service.analyze(doc);
  assert.deepEqual(phases(), ['parse']);
  // Resolution: a type error at its own location.
  s.change(2, [{range: range(0, 0, 0, 0), text: ' '}]);
  s.state.compilerDiagnostics = [{severity: 'error', errorCode: '7576', message: 'Undeclared identifier.', formattedMessage: 'DeclarationError: Undeclared identifier.', sourceLocation: {start: 55, end: 61}}];
  await s.service.analyze(s.service.docs.get(s.uri));
  assert.deepEqual(phases(), ['resolution']);
  assert.deepEqual(s.published().at(-1).diagnostics[0].range, range(0, 55, 0, 61));
  // Verification: compiler clean, proof unproved; a warning next to the compiler rows.
  s.change(3, [{range: range(0, 0, 0, 1), text: ''}]);
  s.state.compilerDiagnostics = [{severity: 'warning', errorCode: '2018', message: 'restrict', formattedMessage: 'Warning: restrict', sourceLocation: {start: 13, end: 20}}];
  s.state.statuses = {f: 'pending'};
  await s.service.verify(s.uri);
  assert.deepEqual(phases(), ['resolution', 'verification']);
  // A compiler failure after an edit keeps the outdated proof row visible next to it, never instead of it.
  s.change(4, [{range: range(0, 0, 0, 0), text: '\n'}]);
  s.state.compilerDiagnostics = [];
  s.service.testing.analyze = async () => {throw Object.assign(new Error('compiler crashed'), {diagnostics: [{severity: 'error', message: 'ParserError: Expected', formattedMessage: 'ParserError: Expected'}]});};
  await assert.rejects(s.service.analyze(s.service.docs.get(s.uri)), /compiler crashed/);
  const latest = s.published().at(-1).diagnostics;
  assert.deepEqual(latest.map(diagnosticPhase), ['parse', 'verification']);
  assert.match(latest[1].message, /^Outdated: /);
});
