import {test} from 'node:test';
import assert from 'node:assert/strict';
import {seeded, minimize} from '../generate.mjs';
import {generate, render} from './storage.mjs';
test('storage generation is deterministic and covers the storage operations', () => {
  const sample = seed => { const rng = seeded(seed); return Array.from({length:500}, () => generate(rng,8)); };
  const records = sample(1204);
  assert.deepEqual(records,sample(1204));
  assert.notDeepEqual(records,sample(1205));
  assert.equal(new Set(records.map(r => r.width)).size,5);
  const text = records.flatMap(r => r.statements).join(' ');
  for (const shape of ['a =','b =','map[','nested[','pair.x =','fixedValues[','values.push','values.pop','delete a','delete map','delete nested','delete pair','delete fixedValues','delete values']) assert.ok(text.includes(shape),shape);
  for (const r of records) {
    assert.equal(render(r).program,r.program);
    assert.equal(r.function,'run()'); assert.deepEqual(r.args,[]);
    assert.equal(r.statements.length,8);
    assert.ok(!r.program.includes('assembly'));
  }
});
test('storage rejects invalid sizes', () => {
  for (const size of [0,33,-1,NaN,1.5]) assert.throws(() => generate(seeded(1),size));
});
test('storage shrinker can delete operations without changing declarations', async () => {
  const original = generate(seeded(4),8);
  const reduced = await minimize(original,async r => ({status:r.statements.length ? 'mismatch' : 'agree'}),render);
  assert.equal(reduced.record.statements.length,1);
  assert.equal(reduced.complete,true);
  assert.ok(reduced.record.program.includes('mapping(uint256 => mapping'));
});

// Force each operation independently so overlapping source substrings cannot
// silently hide a dropped delete or array mutation variant.
test('every storage operation remains an independently reducible block', () => {
  const expected = [
    'a = uint8(0);', 'b = uint8(0);', 'map[uint256(0)] = uint8(0);',
    'nested[uint256(0)][uint256(0)] = uint8(0);',
    'pair.x = uint8(0); pair.y = uint8(0);',
    'fixedValues[uint256(0)] = uint8(0);', 'values.push(uint8(0));',
    'values.push(uint8(0)); values.pop();',
    'values.push(uint8(0)); values[values.length - 1] = uint8(0);',
    'delete a;', 'delete map[uint256(0)];',
    'delete nested[uint256(0)][uint256(0)];', 'delete pair;',
    'delete fixedValues;', 'delete values;',
    'values.push(uint8(0)); delete values[values.length - 1];',
    'pair.x = map[uint256(0)]; b = pair.x;',
    'map[uint256(0)] = uint8(0); nested[uint256(0)][uint256(0)] = map[uint256(0)];',
    'values.push();', 'values.pop();',
    'values.push(uint8(0)); values.pop(); values.push();',
    'values.push(uint8(0)); delete values; values.push();',
    'delete fixedValues[uint256(0)];'
  ];
  for (const [operation, statement] of expected.entries()) {
    const rng = {int: n => n === 23 ? operation : 0, uint32: () => 0};
    const record = generate(rng, 1);
    assert.deepEqual(record.statements, [`{ ${statement} }`]);
    assert.equal(render({...record, statements: []}).statements.length, 0);
  }
});

test('render observes touched mapping paths, sentinels, and packed neighbours', () => {
  const record = render({family:'storage', type:'uint16', width:16, statements:[
    '{ map[uint256(3)] = uint16(257); }',
    '{ nested[uint256(2)][uint256(1)] = map[uint256(3)]; }'
  ]});
  for (const expression of ['a','b','pair.x','pair.y','values.length',
    ...Array.from({length:4}, (_, i) => `fixedValues[${i}]`),
    'map[uint256(0)]','nested[uint256(0)][uint256(0)]',
    'map[uint256(3)]','nested[uint256(2)][uint256(1)]']) {
    assert.equal(record.program.split(`^ uint256(${expression});`).length - 1, 1, expression);
  }
  assert.ok(record.program.includes('i < values.length'));
  assert.ok(record.program.includes('uint256(values[i])'));
});

test('compatibility CLI rejects evidence symlinks into the checkout', async () => {
  const {mkdtempSync, symlinkSync, rmSync} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const {resolve} = await import('node:path');
  const {main} = await import('./storage.mjs');
  const dir = mkdtempSync(resolve(tmpdir(), 'storage-output-'));
  try {
    symlinkSync(resolve(import.meta.dirname, '../../..'), resolve(dir, 'checkout'));
    await assert.rejects(main(['--fuzz','1','1','--family','storage',
      '--compiler','unused','--out',resolve(dir,'checkout','must-not-create')]),
      /output must be outside checkout/);
  } finally { rmSync(dir, {recursive:true, force:true}); }
});

import {storageVectors, storageObservation, storageLeanCalls, storageReplayProgress, storageObserverSource} from './storage.mjs';
import {compareFuzz, finding, validateFinding, findingVerdict} from '../run.mjs';
const word = n => '0x'+BigInt(n).toString(16).padStart(64,'0');
function observedStorage() {
  const record = generate(seeded(1), 1), vectors = storageVectors(record);
  const calls = vectors.map(v => ({...v, failed:false, returnData:word(0)}));
  return {record, vectors, calls};
}

test('exact storage envelope distinguishes a collision in the legacy digest', () => {
  const {vectors, calls} = observedStorage();
  const different = structuredClone(calls);
  different[1].returnData = word(1); different[2].returnData = word(257);
  assert.equal((1n * 257n) ^ 257n, 0n);
  assert.equal(calls[0].returnData, different[0].returnData);
  const actual = compareFuzz(storageObservation(calls,vectors), storageObservation(different,vectors));
  assert.equal(actual.status, 'mismatch');
  const decoded = JSON.parse(Buffer.from(actual.reference.returnData.slice(2),'hex').toString());
  assert.deepEqual(decoded, ['storage-observation-v1', different.map(c => [c.signature,c.args,c.failed,c.returnData])]);
});

test('every storage cell participates in canonical findings and recurrence', () => {
  const {record,vectors,calls} = observedStorage(), lean = storageObservation(calls,vectors);
  for (let i=1; i<calls.length; i++) {
    const changed = structuredClone(calls); changed[i].returnData = word(1);
    const result = compareFuzz(lean,storageObservation(changed,vectors));
    assert.equal(result.status,'mismatch',`cell ${i-1}`);
    const fixture = JSON.parse(JSON.stringify(finding(record,result,'test control').data));
    assert.deepEqual(storageVectors(fixture),vectors);
    validateFinding(fixture);
    assert.equal(findingVerdict(fixture,result),'known-mismatch');
    changed[i].returnData = word(2);
    assert.equal(findingVerdict(fixture,compareFuzz(lean,storageObservation(changed,vectors))),'changed-mismatch');
  }
});

test('failed run preserves exact panic bytes and still requires complete rollback state', () => {
  const {vectors,calls} = observedStorage();
  calls[0] = {...calls[0],failed:true,returnData:'0x4e487b71'+word(0x31).slice(2)};
  const observed = storageObservation(calls,vectors);
  assert.equal(observed.failed,true);
  assert.equal(observed.calls.length,62);
  const different = structuredClone(calls); different[1].returnData = word(1);
  assert.equal(compareFuzz(observed,storageObservation(different,vectors)).status,'mismatch');
  assert.throws(() => storageObservation(calls.slice(0,-1),vectors),/incomplete/);
  different[1].failed = true; different[1].returnData = '0x';
  assert.throws(() => storageObservation(different,vectors),/observer failed/);
});

test('storage observation refuses malformed identities, bounds and scalar bytes', () => {
  const {record,vectors,calls} = observedStorage();
  for (const mutate of [
    cs => {cs[61].args=['59'];}, cs => {cs[0].returnData='0x00';},
    cs => {cs[5].returnData=word(33);}, cs => {cs[3].failed='false';}
  ]) {
    const changed=structuredClone(calls); mutate(changed);
    assert.throws(() => storageObservation(changed,vectors));
  }
  assert.throws(() => storageVectors({...record, program:record.program.replace('storageObserve','otherObserve')}),/observer/);
  const row = {observed:vectors.map(v => ({signature:v.signature, failed:false, values:['0'],revertBytes:[],returnBytes:[]}))};
  assert.deepEqual(storageLeanCalls(row,vectors),calls);
  for (const mutate of [
    r => {r.observed[0].values=['01'];}, r => {r.observed[0].revertBytes=[256];},
    r => {r.observed[0].signature='other()';}, r => {r.observed[0].returnBytes=[0];},
    r => {r.observed[0].values=[];}, r => {r.observed[0].failed=true;}
  ]) {
    const changed=structuredClone(row); mutate(changed);
    assert.throws(() => storageLeanCalls(changed,vectors));
  }
});


test('canonical source requires a live final observer, not commented evidence', () => {
  const {record} = observedStorage();
  const fake = record.program.replace(storageObserverSource,
    `/* ${storageObserverSource} */ function storageObserve(uint256) external pure returns(uint256) { return 0; }`);
  assert.throws(() => storageVectors({...record,program:fake}),/observer/);
  assert.throws(() => storageVectors({...record,program:record.program+' // tail'}),/observer/);
});

test('adaptive replay requires recurring prefixes and complete model observations', () => {
  const {vectors,calls} = observedStorage();
  const actual = calls.map((c,i) => ({signature:c.signature,failed:false,
    values:[i===0?'7':'0'],revertBytes:[],returnBytes:[]}));
  const first = {status:'broken',reason:'runtime expectation mismatch: run()',observed:actual.slice(0,1)};
  const prefix = storageReplayProgress(first,vectors);
  assert.equal(prefix[0].returnData,word(7));
  const complete = storageReplayProgress({status:'working',observed:actual},vectors,prefix);
  assert.equal(compareFuzz(storageObservation(complete,vectors),storageObservation(calls,vectors)).status,'mismatch');
  const changed=structuredClone(actual); changed[0].values=['8'];
  assert.throws(() => storageReplayProgress({status:'working',observed:changed},vectors,prefix),/changed an observed prefix/);
  assert.throws(() => storageReplayProgress(first,vectors,prefix),/no progress/);
  assert.throws(() => storageReplayProgress({status:'working',observed:actual.slice(0,1)},vectors),/omitted/);
  assert.throws(() => storageReplayProgress({...first,reason:'runtime expectation mismatch: wrong()'},vectors),/no progress/);
  assert.throws(() => storageReplayProgress({status:'blocked',reason:'resource exhaustion',observed:actual},vectors),/resource exhaustion/);
});
