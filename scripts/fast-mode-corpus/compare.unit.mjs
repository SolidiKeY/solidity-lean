import test from 'node:test';
import assert from 'node:assert/strict';
import {compareCorpus} from './compare.mjs';
const assumptions = Object.fromEntries(['callback','overflow','tails','order','hash','zeroAddress'].map(k => [k, 'x']));
const row = {source: 'M.lean', contract: 'M.C', sourceId: 1, function: 'f',
  reading: 'solc', sourceSha256: 'a'.repeat(64), requestSha256: 'b'.repeat(64),
  compilationSha256: 'c'.repeat(64), assumptions};
const report = (status, verification) => ({results: [{...row, status, verification}], errors: []});

test('the table retains each mode and reports a disagreement', () => {
  const result = compareCorpus(report('proved', 'native'), report('pending', 'certified'), [row]);
  assert.equal(result.status, 'bug');
  assert.deepEqual([result.table[0].fast, result.table[0].certified], ['proved', 'pending']);
  assert.match(result.findings.join('\n'), /verdict disagreement:.*native=proved, certified=pending/);
});

test('agreement requires matching pin and complete independent reports', () => {
  const fast = report('proved', 'native'), certified = report('proved', 'certified');
  const pin = compareCorpus(fast, certified, [row]).table;
  assert.equal(compareCorpus(fast, certified, [row], pin).status, 'agree');
  assert.equal(compareCorpus(fast, certified, [row], []).status, 'bug');
  assert.equal(compareCorpus({results: [], errors: []}, certified, [row], pin).status, 'bug');
  assert.equal(compareCorpus(report('proved', 'direct'), certified, [row], pin).status, 'bug');
});


test('distinct requests for one function do not overwrite the pinned verdict', () => {
  const other = {...row, requestSha256: 'd'.repeat(64)};
  const make = (first, second, verification) => ({results: [
    {...row, status: first, verification}, {...other, status: second, verification},
  ], errors: []});
  const expected = [row, other];
  const pin = compareCorpus(make('proved', 'pending', 'native'),
    make('proved', 'pending', 'certified'), expected).table;
  const changed = compareCorpus(make('refuted', 'pending', 'native'),
    make('refuted', 'pending', 'certified'), expected, pin);
  assert.equal(changed.status, 'bug');
  assert.match(changed.findings.join('\n'), /differs from the pin/);
});
