import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { declares, validateManifest, validateTable } from './check-dafny-features.mjs';

const original = JSON.parse(readFileSync(new URL('../docs/dafny-features.json', import.meta.url), 'utf8'));
const table = readFileSync(new URL('../docs/dafny-parity.md', import.meta.url), 'utf8');
const copy = () => structuredClone(original);

test('checked inventory retains evidence files and all reference chapters', () => {
  assert.deepEqual(validateManifest(original), []);
});

test('removing or duplicating a family cannot silently reduce coverage', () => {
  const missing = copy();
  missing.features.shift();
  assert.ok(validateManifest(missing).some(e => e === 'missing feature family: preconditions'));
  const duplicate = copy();
  duplicate.features.push(duplicate.features[0]);
  assert.ok(validateManifest(duplicate).some(e => e === 'duplicate feature family: preconditions'));
});

test('upstream evidence must belong to the pinned inspected inventory', () => {
  const m = copy();
  m.upstream.commit = '0'.repeat(40);
  m.features[0].upstream[0] = {path: 'docs/DafnyRef/Unreviewed.md', line: 0};
  const errors = validateManifest(m);
  assert.ok(errors.some(e => e.includes('unexpected upstream commit')));
  assert.ok(errors.some(e => e.includes('uninspected upstream evidence')));
  assert.ok(errors.some(e => e.includes('invalid upstream line')));
});

test('stale and escaping local evidence paths fail offline', () => {
  for (const path of ['Solidity/DoesNotExist.lean', '../outside', '/etc/passwd', 'docs\\README.md', 'docs/../README.md']) {
    const m = copy();
    m.features[0].localEvidence = [path];
    assert.ok(validateManifest(m).some(e => /local evidence/.test(e)), path);
  }
});

test('dropping chapter evidence or source provenance fails', () => {
  const m = copy();
  m.upstream.sources.shift();
  m.features.find(f => f.id === 'modules-refinement').upstream.pop();
  const errors = validateManifest(m);
  assert.ok(errors.some(e => e.includes('missing inspected source')));
  assert.ok(errors.some(e => e === 'uncited reference chapter: Refinement'));
});

test('malformed entries and unsupported status never count as reviewed', () => {
  const m = copy();
  m.features[0].status = 'fully-proved';
  m.upstream.inspectedOn = '2026-02-30';
  m.features.push(null);
  m.upstream.sources.push(null);
  assert.ok(validateManifest(m).some(e => e === 'invalid status: preconditions'));
  assert.ok(validateManifest(m).includes('invalid inspection date'));
  assert.ok(validateManifest(null).includes('manifest must be an object'));
  assert.ok(validateManifest({}).includes('features must be an array'));
});

test('a present or partial family needs a declaration or test that its evidence file states', () => {
  const m = copy();
  m.features[0].shownBy = [];
  m.features[1].shownBy = [{path: m.features[1].localEvidence[0], name: 'noSuchDeclaration'}];
  m.features[2].shownBy = [{path: 'lakefile.toml', name: 'name'}];
  m.features[3].shownBy = [null];
  m.features[4].next = 'a | b';
  const errors = validateManifest(m);
  assert.ok(errors.includes('no declaration or test shows: preconditions'));
  assert.ok(errors.some(e => e.startsWith('evidence is not declared: postconditions')));
  assert.ok(errors.some(e => e.startsWith('invalid declaration evidence: old-state')));
  assert.ok(errors.some(e => e.startsWith('invalid declaration evidence: quantifiers')));
  assert.ok(errors.includes('text breaks the Markdown table: function-frames'));
});

test('a mention, a prefix or a citation is not a declaration', () => {
  assert.ok(declares('a.lean', '@[simp] private theorem A.b? (x : Nat) : x = x := rfl', 'A.b?'));
  assert.ok(declares('a.lean', 'syntax "sol_chain" : tactic', 'sol_chain'));
  assert.ok(!declares('a.lean', '-- theorem foo\nexample := foo', 'foo'));
  assert.ok(!declares('a.lean', '/- outer /- inner -/\ntheorem foo : True := trivial\n-/', 'foo'));
  assert.ok(!declares('a.test.mjs', "/*\ntest('a title', () => {});\n*/", 'a title'));
  assert.ok(!declares('a.lean', 'theorem foobar : True := trivial', 'foo'));
  assert.ok(declares('a.test.mjs', "test('a title', () => {", 'a title'));
  assert.ok(!declares('a.test.mjs', "test('a title extended', () => {", 'a title'));
  assert.ok(!declares('a.md', 'theorem foo : True', 'foo'));
});

test('the document table is the inventory, row by row', () => {
  assert.deepEqual(validateTable(original, table), []);
  const m = copy();
  m.features[2].status = 'present';
  assert.ok(validateTable(m, table).some(e => e.includes('lacks the row: | `old-state`')));
  m.features[2].status = original.features[2].status;
  m.features.pop();
  assert.deepEqual(validateTable(m, table), ['docs/dafny-parity.md has extra or reordered rows']);
});
