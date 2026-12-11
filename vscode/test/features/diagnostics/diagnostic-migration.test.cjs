/* Diagnostic migration scenarios at the feature level: proof, related and ghost
 * display follow edits until fresh results replace them. Injected compiler and
 * verifier; migrated rows are display only, never verification results. */
'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path');
const {ghostRanges} = require('../../../src/diagnostic-state.cjs');
const producer = require('../../../src/server-features/ghost-diagnostics.cjs');
const {range, server, hash} = require('./fixture.cjs');

const source = 'contract C {\n  /// @custom:key ensures \\result == 1\n  function f() public pure returns(uint) { return 1; }\n  function g() public pure returns(uint) { return 2; }\n}';
const last = s => s.published().at(-1);

test('scenario:stale-diagnostics: a batch is never reported for text it was not computed on', async t => {
  const s = server(t, {source, features: [producer]});
  s.state.statuses = {f: 'pending'};
  const doc = s.open(); await s.service.verify(s.uri);
  s.change(2, [{range: range(0, 0, 0, 0), text: '\n'}]);
  // The pre-edit rows are republished only as outdated warnings for version 2.
  assert.equal(last(s).version, 2); assert.equal(last(s).sourceHash, hash(doc.text));
  assert.ok(last(s).diagnostics.every(d => d.message.startsWith('Outdated: ') && d.severity === 2));
  // A result computed for version 1 cannot be published now.
  await assert.rejects(s.service.verify(s.uri, {version: 1}), e => [-32801, -32602].includes(e.code) || /changed|version/i.test(e.message));
  assert.equal(last(s).version, 2);
  await s.flush();
  assert.deepEqual(s.published(producer.method).map(g => g.version), [1, 2]);
});

test('scenario:diagnostics-migrate-incremental and diagnostics-invalid-old-location', async t => {
  const s = server(t, {source, features: [producer]});
  s.state.statuses = {f: 'pending', g: 'pending'};
  s.open(); await s.service.verify(s.uri);
  const before = last(s).diagnostics.map(d => d.range);
  // An insertion on a line above moves both rows down one line.
  s.change(2, [{range: range(1, 0, 1, 0), text: '\n'}]);
  assert.deepEqual(last(s).diagnostics.map(d => d.range), before.map(r => ({start: {...r.start, line: r.start.line + 1}, end: {...r.end, line: r.end.line + 1}})));
  // An edit crossing f's range drops only f's row; g's row keeps its moved location.
  const f = last(s).diagnostics[0].range;
  s.change(3, [{range: {start: {line: f.start.line, character: f.start.character + 1}, end: {line: f.end.line, character: f.end.character + 4}}, text: 'h'}]);
  assert.deepEqual(last(s).diagnostics.map(d => d.data.solidityLean.function), ['g()']);
  // An old row whose location no longer exists is dropped without desynchronizing the edit.
  s.service.docs.get(s.uri).verificationDiagnostics.push({range: range(99, 0, 99, 1), severity: 1, message: 'ghost of a deleted line'});
  s.change(4, [{range: range(0, 0, 0, 0), text: '//\n'}]);
  assert.equal(s.service.docs.get(s.uri).version, 4);
  assert.deepEqual(last(s).diagnostics.map(d => d.data?.solidityLean.function), ['g()']);
  await s.flush();
  const text = s.service.docs.get(s.uri).text;
  assert.deepEqual(s.published(producer.method).at(-1).diagnostics.map(d => d.range), ghostRanges(text));
});

test('scenario:diagnostics-selective-reverification keeps unverified siblings outdated', async t => {
  const s = server(t, {source});
  s.state.statuses = {f: 'pending', g: 'pending'};
  s.open(); await s.service.verify(s.uri);
  s.change(2, [{range: range(0, 0, 0, 0), text: '\n'}]);
  s.state.statuses = {f: 'proved'};
  await s.service.verify(s.uri, {contract: 'C', function: 'f()'});
  const rows = last(s).diagnostics;
  assert.deepEqual(rows.map(d => [d.data.solidityLean.function, d.message.startsWith('Outdated: ')]), [['g()', true]]);
});

test('scenario:diagnostics-dependency-invalidation discards proof display when an import changes', async t => {
  const s = server(t, {source});
  s.state.statuses = {f: 'pending'};
  const doc = s.open(); await s.service.verify(s.uri);
  assert.equal(last(s).diagnostics.length, 1);
  const dependency = path.join(s.root, 'Dep.sol'); fs.writeFileSync(dependency, 'changed');
  doc.compiled.project = {files: {dep: {path: dependency, text: 'original', hash: hash('original')}}};
  s.state.statuses = {};
  await s.service.analyze(doc).catch(() => {});
  assert.equal(doc.report, null); assert.deepEqual(doc.verificationDiagnostics, []);
  assert.ok(last(s).diagnostics.every(d => d.source !== 'Solidity Lean'));
  assert.ok(s.published('solidityLean/invalidated').length >= 1);
});

test('scenario:reference-diagnostic-migration and diagnostics-foreign-range-isolation', async t => {
  const s = server(t, {source});
  const doc = s.open();
  const other = 'file:///elsewhere/Other.sol';
  doc.verificationDiagnostics = [{range: range(2, 11, 2, 14), severity: 1, message: 'failed', source: 'Solidity Lean', relatedInformation: [
    {location: {uri: s.uri, range: range(1, 6, 1, 38)}, message: 'this postcondition'},
    {location: {uri: other, range: range(1, 6, 1, 38)}, message: 'same coordinates in another file'}]}];
  s.change(2, [{range: range(0, 0, 0, 0), text: '// moved\n'}]);
  const [row] = last(s).diagnostics;
  assert.deepEqual(row.range, range(3, 11, 3, 14));
  assert.deepEqual(row.relatedInformation.map(r => [r.location.uri, r.location.range]), [[s.uri, range(2, 6, 2, 38)], [other, range(1, 6, 1, 38)]]);
  assert.equal(row.message, 'Outdated: failed'); assert.equal(row.severity, 2);
});

test('scenario:diagnostic-close-reopen never restores migrated, related or ghost display', async t => {
  const s = server(t, {source, features: [producer]});
  s.state.statuses = {f: 'pending'};
  const doc = s.open(); await s.service.verify(s.uri);
  s.change(2, [{range: range(0, 0, 0, 0), text: '\n'}]);
  s.service.close(s.uri); await s.flush();
  assert.deepEqual(last(s), {uri: s.uri, version: 2, sourceHash: hash(doc.text), synchronizationId: undefined, diagnostics: []});
  assert.deepEqual(s.published(producer.method).at(-1).diagnostics, []);
  const reopened = s.open(2, doc.text);
  assert.equal(reopened.verificationDiagnostics, undefined); assert.equal(reopened.report, undefined);
  await s.service.analyze(reopened); await s.flush();
  assert.ok(last(s).diagnostics.every(d => !d.message.startsWith('Outdated: ')));
  assert.deepEqual(s.published(producer.method).at(-1).diagnostics.map(d => d.range), ghostRanges(doc.text));
});
