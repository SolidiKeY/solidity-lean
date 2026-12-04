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
