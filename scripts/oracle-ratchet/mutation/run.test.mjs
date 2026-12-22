import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {OPS, apply, buildError, compareRow, familyOf, judge, options, runOutcome, segments, table, upstreamOrder} from './run.mjs';

const read = p => readFileSync(new URL('../../../' + p, import.meta.url), 'utf8');
const mutants = JSON.parse(read('docs/audits/direction-tools/mutation-run/mutants.json'));
const manifest = JSON.parse(read('scripts/oracle-ratchet/manifest.json'));

test('mutants apply by text, exactly once, wherever the text now is', () => {
  const m = {id: 'X', old: 'x + y', new: '$& - y', line: 99};
  assert.equal(apply('a\nx + y\n', m), 'a\n$& - y\n');
  assert.throws(() => apply('x + y, x + y', m), /occurs 2 times/);
  assert.throws(() => apply('', m), /occurs 0 times/);
  const source = read(OPS), ops = mutants.filter(m => m.path === OPS);
  assert.equal(ops.length, 30);
  for (const m of ops) assert.notEqual(apply(source, m), source);
});

test('a row is compared with its pin, never with a guess', () => {
  const known = {pin: 'known-mismatch', outcome: 'o'};
  assert.equal(compareRow({pin: 'agree'}, {observed: 'agree'}), 'same');
  assert.equal(compareRow({pin: 'agree'}, {observed: 'mismatch', outcome: 'o'}), 'differs');
  assert.equal(compareRow(known, {observed: 'mismatch', outcome: 'o'}), 'same');
  assert.equal(compareRow(known, {observed: 'mismatch', outcome: 'p'}), 'differs');
  assert.equal(compareRow(known, {observed: 'agree'}), 'differs');
  assert.equal(compareRow({pin: 'agree'}, {observed: 'blocked'}), 'blocked');
  assert.throws(() => compareRow(undefined, {id: 'new', observed: 'agree'}), /not in the manifest/);
});

const pins = new Map(['a', 'b', 'c'].map(id => [id, {id, pin: 'agree'}]));
const agree = id => ({id, observed: 'agree'}), blocked = id => ({id, observed: 'blocked', reason: 'tool'});
const mismatch = id => ({id, observed: 'mismatch', outcome: 'o'});

test('the first difference stops the replay', async () => {
  let pulled = 0;
  const batches = function* () { for (const b of [[agree('a'), mismatch('b')], [mismatch('c')]]) { pulled++; yield b; } };
  const r = await judge(pins, batches());
  assert.deepEqual([r.verdict, r.case, pulled], ['caught', 'b', 1]);
  pulled = 0;
  assert.equal((await judge(pins, batches(), {all: true})).differs.length, 2);
  assert.equal(pulled, 2);
});

test('survival needs every case; a blocked or missing one is not-run', async () => {
  assert.equal((await judge(pins, [[agree('a'), agree('b')], [agree('c')]])).verdict, 'survived');
  assert.match((await judge(pins, [[agree('a'), blocked('b'), agree('c')]])).reason, /1 blocked, first b: tool/);
  assert.match((await judge(pins, [[agree('a'), agree('b')]])).reason, /1 manifest cases not replayed, first c/);
  assert.equal((await judge(pins, [[blocked('a')], [mismatch('b')]])).verdict, 'caught');
  await assert.rejects(judge(pins, [[agree('a'), agree('a')]]), /duplicate case/);
});

test('segments cover every part once, the most relevant first', () => {
  const families = manifest.config.fuzz.families, parts = [...families.map(f => 'fuzz:' + f), 'findings', 'upstream'].sort();
  const of = id => segments(mutants.find(m => m.id === id), families);
  for (const m of [null, ...mutants]) assert.deepEqual([...segments(m, families)].sort(), parts);
  assert.deepEqual(['M01', 'M22', 'M24', 'M25', 'M27'].map(id => of(id)[0]),
    ['fuzz:arithmetic', 'fuzz:control', 'upstream', 'upstream', 'fuzz:control']);
  assert.deepEqual(upstreamOrder(['t/a/x', 't/operators/y', 't/z/w']), ['t/operators/y', 't/a/x', 't/z/w']);
});

test('the table lists every mutant and marks those outside Ops.lean', () => {
  const witnesses = [{id: 'M01', program: 'unused', generator: 'unused'},
    {id: 'M02', program: 'pragma solidity 0.8.38; contract G { }', generator: 'storage'}];
  const rows = table([{id: 'M01', verdict: 'caught', case: 'fuzz:abi:1:2:h'}, {id: 'M02', verdict: 'survived', cases: 7}],
    mutants, witnesses).split('\n').map(r => r.split('\t'));
  assert.equal(rows.length, 1 + mutants.length);
  assert.ok(rows.every(r => r.length === 7));
  assert.deepEqual(rows[1].slice(2), ['caught', 'fuzz:abi', 'fuzz:abi:1:2:h', '', '']);
  assert.deepEqual(rows[2].slice(2), ['survived', '', 'all 7 cases as pinned', 'contract G { }', 'storage']);
  assert.deepEqual(rows[3].slice(2, 5), ['not-run', '', 'no result']);
  assert.equal(rows.filter(r => r[2] === 'out-of-reach').length, 9);
  assert.equal(familyOf('finding:arithmetic-0.json'), 'finding:arithmetic');
  assert.equal(familyOf('upstream:test/x.sol'), 'upstream');
});

test('every witness names one Ops.lean mutant', () => {
  const witnesses = JSON.parse(readFileSync(new URL('./witnesses.json', import.meta.url), 'utf8'));
  assert.equal(new Set(witnesses.map(w => w.id)).size, witnesses.length);
  for (const w of witnesses) {
    assert.ok(mutants.some(m => m.id === w.id && m.path === OPS));
    assert.match(w.program, /contract Generated \{.*function run\(\).*\}$/);
    assert.ok(w.generator && [undefined, 'run'].includes(w.via));
  }
});

test('the scratch worktree stays outside the checkout', () => {
  const inside = new URL('../../../scratch', import.meta.url).pathname, args = ['--compiler', 'solc.js', '--out'];
  assert.throws(() => options([...args, inside]), /outside the checkout/);
  assert.deepEqual(options([...args, join(tmpdir(), 'x'), '--ids', 'M01,M02']).ids, ['M01', 'M02']);
  assert.throws(() => options([...args, tmpdir(), '--jobs', '0']), /invalid/);
  assert.throws(() => options([...args, tmpdir(), '--bogus']), /unknown or incomplete/);
});

test('a build failure names its errors, and a crash stays visible', () => {
  assert.equal(buildError('✖ [1/2] Building A\nerror: A.lean:1:2: `rfl` failed\nerror: Lean exited with code 1\nerror: build failed'),
    'build failure: error: A.lean:1:2: `rfl` failed');
  assert.match(buildError('error: Lean exited with code 135\nerror: build failed'), /code 135/);
  assert.match(buildError('no such command'), /no such command/);
});

test('the outcome of #run is a value, a failure or unreadable', () => {
  assert.deepEqual(['revert\n', 'panic\n', 'ok\nreturns 0\n', 'ok\nreturns -1\n'].map(runOutcome), ['failed', 'failed', '0', '-1']);
  assert.match(runOutcome('error: unknown identifier'), /^unreadable/);
});
