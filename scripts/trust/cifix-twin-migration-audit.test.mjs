import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {audit, bindProducer, checkedReceiptReader, readFrozenInventory} from './cifix-twin-migration-audit.mjs';

const baseline = readFrozenInventory();
const tree = 'a'.repeat(40);
const families = {
  'interpreter': /(?:\.unsafe_impl_\d+|\.evalNames|\.evalQuoteOpt)$/u,
  'memo/frame': /^Solidity\.(?:CallMemo|QMemo|RecThunk)\./u,
  'loop': /^Solidity\.(?:TLoop\.run|Evm\.loopRun)$/u,
};
const identity = ({module, declaration, implementation}) => ({module, declaration, implementation});

function fixture() {
  const reference = {schema: 1, rows: structuredClone(baseline.rows.filter(row => !row.links.length))};
  const candidate = {schema: 1, tree, rows: reference.rows.map(row => ({
    ...identity(row),
    family: Object.entries(families).find(([, pattern]) => pattern.test(row.declaration))[0],
    kernelEquality: null, migration: null,
  }))};
  const receipts = new Map();
  const currentRows = structuredClone(baseline.rows);
  const run = () => audit(reference, candidate, {
    anchor: baseline, tree, currentRows,
    readReceipt(path) {
      assert.ok(receipts.has(path), 'receipt missing');
      return receipts.get(path);
    },
  });
  const migrate = (row, changes = {}) => {
    const replacement = 'Solidity.V2.replacement';
    const path = row.declaration + '.json';
    const bytes = JSON.stringify({schema: 1, tree, ...identity(row), replacement,
      status: 'checked-v2-migration', ...changes});
    receipts.set(path, bytes);
    row.migration = {replacement, path, sha256: createHash('sha256').update(bytes).digest('hex')};
  };
  return {reference, candidate, currentRows, run, migrate, receipts};
}

test('complete exact open inventory of all three families is order independent', () => {
  const {candidate, run} = fixture();
  candidate.rows.reverse();
  const result = run();
  assert.equal(result.ok, true);
  assert.deepEqual(Object.fromEntries(Object.keys(families).map(
    family => [family, result.rows.filter(row => row.family === family).length])),
  {'interpreter': 21, 'memo/frame': 5, 'loop': 2});
  assert.equal(result.v1EqualityGaps.length, 28);
  assert.deepEqual(result.openObligations, result.v1EqualityGaps);
  assert.deepEqual(result.historicalEvidence, {status: 'UNVERIFIABLE', decision: 'H151'});
});

test('same-count substitution reports both sides, duplication and wrong family', () => {
  const {candidate, run} = fixture();
  const original = identity(candidate.rows[0]);
  candidate.rows[0].implementation = 'Solidity.Different';
  candidate.rows[1].family = 'loop';
  candidate.rows.push({...candidate.rows[2]});
  const result = run();
  const {missing, extra, duplicate, substituted, misclassified} = result.diagnostics;
  assert.equal(result.ok, false);
  assert.deepEqual(missing.map(identity), [original]);
  assert.deepEqual(extra, [identity(candidate.rows[0])]);
  assert.deepEqual(substituted, [{actual: extra[0], expected: [original]}]);
  assert.equal(duplicate.length, 1);
  assert.equal(misclassified.length, 1);
});

test('compiler-generated substitution reports both renumbered names', () => {
  const {candidate, currentRows, run} = fixture();
  const row = candidate.rows.find(row => row.declaration === 'Solidity.Seq.prove.unsafe_impl_23');
  const original = identity(row);
  row.declaration = 'Solidity.Seq.prove.unsafe_impl_11';
  row.implementation = 'Solidity.Seq.prove.unsafe_11';
  currentRows.push({...identity(row), extern: false, links: ['Solidity.renumberedEquality']});
  const result = run();
  assert.equal(result.ok, false);
  assert.deepEqual(result.diagnostics.missing.map(identity), [original]);
  assert.deepEqual(result.diagnostics.extra, [identity(row)]);
  assert.deepEqual(result.diagnostics.substituted, [{actual: identity(row), expected: [original]}]);
  assert.deepEqual(result.v1EqualityGaps.find(pair => pair.declaration === original.declaration), original);
});

test('generated substitutions require both stems and module when neither name matches', () => {
  for (const changes of [
    {module: 'Solidity.Other'},
    {implementation: 'Solidity.Seq.other.unsafe_11'},
  ]) {
    const {candidate, run} = fixture();
    const row = candidate.rows.find(row => row.declaration === 'Solidity.Seq.prove.unsafe_impl_23');
    Object.assign(row, {
      declaration: 'Solidity.Seq.prove.unsafe_impl_11',
      implementation: 'Solidity.Seq.prove.unsafe_11',
      ...changes,
    });
    const result = run();
    assert.equal(result.ok, false);
    assert.equal(result.diagnostics.missing.length, 1);
    assert.equal(result.diagnostics.extra.length, 1);
    assert.deepEqual(result.diagnostics.substituted, []);
  }
});

test('reference and candidate cannot jointly substitute or drop a frozen pair', () => {
  const {reference, candidate, run} = fixture();
  reference.rows[0] = {...reference.rows[0], implementation: 'Solidity.Different'};
  candidate.rows[0].implementation = 'Solidity.Different';
  assert.throws(run, /differs from the frozen/u);
  reference.rows.shift();
  candidate.rows.shift();
  assert.throws(run, /differs from the frozen/u);
});

test('valid v2 migration leaves the v1 gap; only checked exact equality closes it', () => {
  const {candidate, currentRows, run, migrate} = fixture();
  const [v2, eq] = candidate.rows;
  migrate(v2);
  eq.kernelEquality = 'Solidity.checkedEquality';
  currentRows.find(row => row.declaration === eq.declaration).links = [eq.kernelEquality];
  const result = run();
  assert.equal(result.ok, true);
  assert.equal(result.rows[0].migration.replacement, v2.migration.replacement);
  assert.equal(result.rows[1].kernelEquality, eq.kernelEquality);
  assert.equal(result.v1EqualityGaps.length, 27);
  assert.equal(result.openObligations.length, 26);
  assert.deepEqual(result.v1EqualityGaps[0], identity(v2));
});

test('a theorem from a different pair cannot support an equality claim', () => {
  const {candidate, currentRows, run} = fixture();
  candidate.rows[0].kernelEquality = currentRows.find(row => row.links.length).links[0];
  const result = run();
  assert.equal(result.ok, false);
  assert.match(result.diagnostics.invalidEvidence[0].reason, /original-pair/u);
  assert.equal(result.v1EqualityGaps.length, 28);
});

test('receipt from another pair, replacement or tree and corrupt digests fail', () => {
  for (const changes of [{tree: 'b'.repeat(40)}, {implementation: 'Solidity.Different'},
    {replacement: 'Solidity.V2.other'}, {status: 'proposed'}]) {
    const {candidate, run, migrate} = fixture();
    migrate(candidate.rows[0], changes);
    const result = run();
    assert.equal(result.ok, false);
    assert.match(result.diagnostics.invalidEvidence[0].reason, /does not bind/u);
    assert.equal(result.openObligations.length, 28);
  }
  const {candidate, run, migrate} = fixture();
  migrate(candidate.rows[0]);
  candidate.rows[0].migration.sha256 = '0'.repeat(64);
  assert.match(run().diagnostics.invalidEvidence[0].reason, /digest mismatch/u);
  candidate.tree = 'b'.repeat(40);
  assert.throws(run, /current tree mismatch/u);
});

test('a candidate-defined digest cannot substitute for an externally supplied receipt', () => {
  const {candidate, run, migrate, receipts} = fixture();
  migrate(candidate.rows[0]);
  receipts.clear();
  const result = run();
  assert.equal(result.ok, false);
  assert.match(result.diagnostics.invalidEvidence[0].reason, /receipt missing/u);
  assert.equal(result.openObligations.length, 28);
});

test('an additional conflicting pair does not replace a retained original', () => {
  const {candidate, run} = fixture();
  candidate.rows.push({...candidate.rows[0], implementation: 'Solidity.Different'});
  const result = run();
  assert.equal(result.ok, false);
  assert.equal(result.diagnostics.extra.length, 1);
  assert.deepEqual(result.diagnostics.missing, []);
  assert.deepEqual(result.diagnostics.substituted, []);
});

test('a duplicate and its wrong family are both reported in either row order', () => {
  for (const wrongFirst of [true, false]) {
    const {candidate, run} = fixture();
    const correct = candidate.rows[0];
    const wrong = {...correct, family: 'loop'};
    candidate.rows.splice(0, 1, ...(wrongFirst ? [wrong, correct] : [correct, wrong]));
    const result = run();
    assert.equal(result.ok, false);
    assert.deepEqual(result.diagnostics.duplicate.map(identity), [identity(correct)]);
    assert.deepEqual(result.diagnostics.misclassified.map(identity), [identity(correct)]);
    assert.deepEqual(result.diagnostics.missing, []);
  }
});

test('an omitted or invalid candidate claim leaves fresh equality evidence intact', () => {
  for (const claim of [null, 'Solidity.uncheckedClaim']) {
    const {candidate, currentRows, run} = fixture();
    const row = candidate.rows[0];
    const theorem = 'Solidity.checkedEquality';
    row.kernelEquality = claim;
    currentRows.find(current => current.declaration === row.declaration).links = [theorem];
    const result = run();
    assert.equal(result.ok, false);
    assert.equal(result.diagnostics.invalidEvidence.length, 1);
    assert.equal(result.rows[0].kernelEquality, theorem);
    assert.equal(result.v1EqualityGaps.length, 27);
    assert.equal(result.openObligations.length, 27);
  }
});

test('completed reference binds exact labels to all 28 sites, independently of order', () => {
  const {reference, candidate, run} = fixture();
  for (const [i, row] of candidate.rows.entries()) {
    reference.rows[i].family = row.family;
  }
  reference.rows.reverse();
  assert.equal(run().ok, true);
  for (const row of candidate.rows) {
    const expected = row.family;
    row.family = expected === 'interpreter' ? 'memo/frame' : 'interpreter';
    const result = run();
    assert.equal(result.ok, false);
    assert.deepEqual(result.diagnostics.misclassified, [{...identity(row), actual: row.family, expected}]);
    row.family = expected;
  }
});

test('reject partial, split, collapsed and compiler-provenance reference families', () => {
  for (const label of [
    row => ({'loop': 'interpreter', 'interpreter': 'loop', 'memo/frame': 'memo/frame'})[row.family],
    (row, i) => i ? row.family : undefined,
    (row, i) => i ? row.family : 'memo/frame',
    row => row.family === 'loop' ? 'interpreter' : row.family,
    (_, i, original) => original.compilerGenerated ? 'generated' :
      original.implementationUnsafe ? 'unsafe' : 'safe',
  ]) {
    const {reference, candidate, run} = fixture();
    reference.rows.forEach((row, i) => {
      row.family = candidate.rows[i].family = label(candidate.rows[i], i, row);
    });
    assert.throws(run, /famil/u);
  }
});

test('a reference cannot relabel a frozen bridge as extern', () => {
  const {reference, run} = fixture();
  reference.rows[0].extern = true;
  assert.throws(run, /metadata/u);
});

function replayFixture() {
  const {reference, candidate, currentRows} = fixture();
  const declaration = 'Solidity.TLoop.run';
  const loop = currentRows.find(row => row.declaration === declaration);
  const output = {
    axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    rows: candidate.rows.map(row => [row.declaration, row.implementation, row.family,
      row.declaration === declaration ? 'typedLoop' : '-']),
  };
  const run = () => {
    const bound = bindProducer(output, currentRows, tree);
    return audit(reference, bound.candidate, {anchor: baseline, tree, currentRows, readReceipt: bound.readReceipt});
  };
  return {loop, output, run};
}

test('direct producer joins an exact current equality with a separate migration', () => {
  const {loop, run} = replayFixture();
  assert.equal(run().v1EqualityGaps.length, 28);
  loop.links = ['Solidity.TLoop.checked'];
  const result = run();
  assert.equal(result.ok, true);
  const row = result.rows.find(row => row.declaration === loop.declaration);
  assert.equal(row.kernelEquality, loop.links[0]);
  assert.equal(row.migration.replacement, 'typedLoop');
  assert.equal(result.v1EqualityGaps.length, 27);
});

test('direct producer cannot inherit a module from the frozen pair', () => {
  for (const change of [{module: 'Solidity.Moved'}, {implementation: 'Solidity.Other'}, {extern: true}]) {
    const {loop, run} = replayFixture();
    Object.assign(loop, change, {links: ['Solidity.unrelated']});
    const result = run();
    assert.equal(result.ok, false);
    assert.equal(result.diagnostics.missing.length, 1);
    assert.equal(result.diagnostics.extra.length, 1);
    assert.equal(result.diagnostics.substituted.length, 1);
    assert.equal(result.v1EqualityGaps.length, 28);
    assert.equal(result.openObligations.length, 28);
  }
});

test('direct producer refuses absent or nonstandard transitive proof dependencies', () => {
  for (const axioms of [undefined, ['propext', 'sorryAx'], ['Solidity.assumption']]) {
    const {output, run} = replayFixture();
    output.axioms = axioms;
    assert.throws(run, /migration proof dependencies/u);
  }
});

test('checked receipts come only from a separate directory and stay inside it', () => {
  const root = mkdtempSync(join(tmpdir(), 'cifix-receipts-'));
  try {
    const [receipts, candidates, outside] = ['receipts', 'candidates', 'outside'].map(name => {
      mkdirSync(join(root, name));
      return join(root, name);
    });
    mkdirSync(join(receipts, 'inventory'));
    writeFileSync(join(receipts, 'inventory', 'ok.json'), 'checked');
    writeFileSync(join(outside, 'forged.json'), 'forged');
    symlinkSync(join(outside, 'forged.json'), join(receipts, 'link.json'));
    const read = checkedReceiptReader(receipts, candidates);
    assert.equal(read('inventory/ok.json').toString(), 'checked');
    assert.throws(() => checkedReceiptReader(undefined, candidates)('inventory/ok.json'), /is required/u);
    assert.throws(() => checkedReceiptReader('', candidates)('inventory/ok.json'), /is required/u);
    assert.throws(() => checkedReceiptReader(receipts, receipts)('inventory/ok.json'), /separate directory/u);
    assert.throws(() => read(join(receipts, 'inventory', 'ok.json')), /must be relative/u);
    for (const path of ['../outside/forged.json', 'link.json', '.']) {
      assert.throws(() => read(path), /escapes checked receipts/u);
    }
    assert.throws(() => read('inventory/absent.json'), /ENOENT/u);
  } finally {
    rmSync(root, {recursive: true, force: true});
  }
});
