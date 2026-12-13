import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {check as leanDataCheck} from './lean-data.mjs';
import {options, fuzzRow, upstreamRow, upstreamOutcome, pinsFrom, partOf, outcome, workingList, trackedFindings, triaged, DEFAULT_CONFIG} from './run.mjs';

const lean = {status: 'observed', failed: true, returnData: '0x'};
const reference = {status: 'observed', failed: false, returnData: '0x01'};

test('differential results map to rows; outcomes fingerprint both sides', () => {
  assert.deepEqual(fuzzRow('a', {status: 'agree', lean, reference: lean}), {id: 'a', observed: 'agree'});
  const m = fuzzRow('m', {status: 'mismatch', lean, reference});
  assert.equal(m.observed, 'mismatch');
  assert.equal(m.outcome, outcome({lean, reference}));
  assert.notEqual(m.outcome, outcome({lean: reference, reference: lean}));
  assert.equal(fuzzRow('b', {status: 'blocked', reason: 'x'}).observed, 'blocked');
  assert.equal(fuzzRow('i', {status: 'invalid', reason: 'solc'}).observed, 'blocked');
});

test('upstream rows: working agrees, broken mismatches by reason, the rest is blocked', () => {
  assert.equal(upstreamRow('u', {status: 'working', stage: 'lean-runtime'}).observed, 'agree');
  assert.equal(upstreamRow('u', {status: 'working', stage: 'compiler-diagnostics'}).observed, 'blocked');
  const b1 = upstreamRow('u', {status: 'broken', reason: 'r1'}), b2 = upstreamRow('u', {status: 'broken', reason: 'r2'});
  assert.equal(b1.observed, 'mismatch');
  assert.notEqual(b1.outcome, b2.outcome);
  assert.equal(upstreamRow('u', {status: 'blocked'}).observed, 'blocked');
  // Same first failing call, different model observation: a different outcome.
  const call = values => ({status: 'broken', reason: 'runtime expectation mismatch: f()', variants: [
    {pipeline: 'legacy', status: 'broken', reason: 'runtime expectation mismatch: f()',
      observed: [{signature: 'f()', failed: false, values, revertBytes: [], returnBytes: []}]}]});
  assert.notEqual(upstreamOutcome(call(['1'])), upstreamOutcome(call(['2'])));
  assert.equal(upstreamOutcome(call(['1'])), upstreamOutcome(call(['1'])));
  assert.equal(upstreamRow('u', undefined).observed, 'blocked');
});

test('pins: blocked rows are not oracle cases; findings keep their id', () => {
  const rows = [{id: 'fuzz:x:1', observed: 'agree'}, {id: 'finding:f.json', observed: 'mismatch', outcome: 'o'},
    {id: 'upstream:p', observed: 'blocked'}];
  assert.deepEqual(pinsFrom(rows, r => r.id === 'finding:f.json' ? 'f.json' : undefined), [
    {id: 'finding:f.json', pin: 'known-mismatch', finding: 'f.json', outcome: 'o'},
    {id: 'fuzz:x:1', pin: 'agree'}]);
});

test('triage accepts only a committed fixture with the same outcome', () => {
  const triage = {duplicates: {'fuzz:a:1': {finding: 'f.json'}}};
  const outcomes = new Map([['f.json', 'o1']]);
  assert.equal(triaged('fuzz:a:1', {outcome: 'o1'}, outcomes, triage), 'f.json');
  assert.equal(triaged('fuzz:a:2', {outcome: 'o1'}, outcomes, triage), undefined);
  assert.throws(() => triaged('fuzz:a:1', {outcome: 'o2'}, outcomes, triage));
  assert.throws(() => triaged('fuzz:a:1', {outcome: 'o1'}, new Map(), triage));
});

test('parts and options', () => {
  assert.equal(partOf('finding:a.json'), 'findings');
  assert.equal(partOf('fuzz:abi:1:2:h'), 'fuzz');
  assert.equal(partOf('upstream:test/x.sol'), 'upstream');
  assert.throws(() => options(['--out', '/tmp/x']));
  assert.throws(() => options(['--compiler', 'c', '--out', process.cwd()]));
  assert.throws(() => options(['--compiler', 'c', '--out', '/tmp/x', '--update', '--admit-new-mismatch']));
  assert.throws(() => options(['--compiler', 'c', '--out', '/tmp/x', '--parts', 'model']));
  const o = options(['--compiler', 'c', '--out', '/tmp/x', '--parts', 'fuzz']);
  assert.deepEqual(o.parts, ['fuzz']);
  assert.equal(o.update, false);
});

test('the committed manifest is well formed and its upstream cases are on the working list', () => {
  const m = JSON.parse(readFileSync(new URL('./manifest.json', import.meta.url)));
  const ids = m.cases.map(c => c.id);
  assert.equal(new Set(ids).size, ids.length);
  for (const c of m.cases) {
    assert.ok(['agree', 'known-mismatch'].includes(c.pin));
    if (c.pin === 'known-mismatch') assert.ok(c.finding && c.outcome);
  }
  // Every known mismatch names its finding: a committed fixture for findings and fuzz pins,
  // the upstream fixture itself for upstream pins.
  const fixtures = new Set(trackedFindings().map(p => p.split('/').at(-1)));
  for (const c of m.cases.filter(c => c.pin === 'known-mismatch'))
    assert.ok(partOf(c.id) === 'upstream' ? c.finding === c.id : fixtures.has(c.finding), c.id + ' -> ' + c.finding);
  const working = new Set(workingList(m.config?.upstream ?? DEFAULT_CONFIG.upstream).map(p => 'upstream:' + p));
  for (const id of ids.filter(i => partOf(i) === 'upstream')) assert.ok(working.has(id), id);
});

test('the goal module carries the committed manifest (lean-data.mjs check)', () => {
  assert.doesNotThrow(() => leanDataCheck());
});
