import {test} from 'node:test';
import assert from 'node:assert/strict';
import {generate, seeded} from './generate.mjs';
import {operators, render} from './families/arithmetic.mjs';
test('seeded generation is reproducible and varies with seed', () => {
  const sample = seed => [...generate(seed, 100)];
  assert.deepEqual(sample(123), sample(123));
  assert.notDeepEqual(sample(123), sample(124));
});
test('arithmetic corpus covers all widths, signs, modes and operators', () => {
  const records = [...generate(1126, 20000)];
  assert.equal(new Set(records.map(r => r.width)).size, 32);
  for (let width = 8; width <= 256; width += 8)
    for (const signed of [false, true]) for (const unchecked of [false, true])
      assert.ok(records.some(r => r.width === width && r.signed === signed && r.unchecked === unchecked));
  for (const op of operators) assert.ok(records.some(r => r.statements.some(s => s.includes(` ${op} `))));
  for (const r of records) {
    const bits = BigInt(r.width - Number(r.signed));
    const min = r.signed ? -(1n << bits) : 0n, max = (1n << bits) - 1n;
    for (const n of [r.a, r.b]) assert.ok(BigInt(n) >= min && BigInt(n) <= max);
    assert.equal(render(r).program, r.program);
    assert.equal(r.function, 'run()');
  }
});
test('invalid generator inputs are refused', () => {
  for (const seed of [-1, 2 ** 32, NaN]) assert.throws(() => seeded(seed));
  assert.throws(() => [...generate(1, 1, {family:'constructor'})]);
  assert.throws(() => [...generate(1, 0)]);
  assert.throws(() => [...generate(1, 1, {size:0})]);
});

import {minimize, literalReductions} from './generate.mjs';
const specimen = () => render({family:'arithmetic', type:'uint8', width:8,
  signed:false, unchecked:false, a:'100', b:'50',
  statements:['a = a + b;', 'a = a << uint256(32);', 'a = a * b;']});
test('shrinking reaches a statement/literal fixed point and returns fresh observations', async () => {
  const evaluate = async r => ({status:r.statements.some(s => s.includes('<<')) ? 'mismatch' : 'agree', program:r.program});
  const reduced = await minimize(specimen(), evaluate, render);
  assert.equal(reduced.complete, true);
  assert.deepEqual(reduced.record.statements, ['a = a << uint256(0);']);
  assert.equal(reduced.record.a, '0'); assert.equal(reduced.record.b, '0');
  assert.equal(reduced.observation.program, reduced.record.program);
  assert.equal((await minimize(reduced.record, evaluate, render)).record.program, reduced.record.program);
});
test('shrinking refuses unreproduced failures and never accepts blocked candidates', async () => {
  await assert.rejects(minimize(specimen(), async () => ({status:'blocked'}), render), /reproduced/);
  const original = specimen();
  const evaluate = async r => ({status:r.program === original.program ? 'mismatch' : 'blocked'});
  const result = await minimize(original, evaluate, render);
  assert.equal(result.record.program, original.program);
  assert.equal(result.complete, false); assert.ok(result.unresolved > 0);
  assert.match(result.minimality, /incomplete/);
});
test('shrinking revisits deletions made possible by literal reduction', async () => {
  const evaluate = async r => ({status:r.a === '0' || r.statements.length === 3 ? 'mismatch' : 'agree'});
  const result = await minimize(specimen(), evaluate, render);
  assert.deepEqual(result.record.statements, []);
  assert.equal(result.record.a, '0');
});
test('literal reductions strictly decrease magnitude and preserve type tokens', () => {
  assert.deepEqual(literalReductions('0'), []);
  assert.deepEqual(literalReductions('-1'), ['0']);
  assert.deepEqual(literalReductions('-8'), ['0', '1', '-1', '-4']);
});

test('minimization reaches a statement/literal fixed point and keeps observations', async () => {
  const record = render({...generate(1, 1).next().value, a:'128', b:'128',
    statements:['a = a + b;', 'a = a << uint256(128);', 'a = ~a;']});
  const observe = async r => ({status:r.statements.some(s => s.includes('<<')) && BigInt(r.a) >= 3n &&
    /uint256\([1-9]/.test(r.program) ? 'mismatch' : 'agree', program:r.program});
  const result = await minimize(record, observe, render);
  assert.deepEqual(result.record.statements, ['a = a << uint256(1);']);
  assert.equal(result.record.a, '4');
  assert.equal(result.record.b, '0');
  assert.equal(result.observation.program, result.record.program);
  const again = await minimize(result.record, observe, render);
  assert.equal(again.record.program, result.record.program);
});
test('minimization rejects blocked candidates and can delete an entire body', async () => {
  const record = generate(2, 1).next().value;
  const blocked = await minimize(record, async r => ({status:r.program === record.program ? 'mismatch' : 'blocked'}), render);
  assert.equal(blocked.record.program, record.program);
  const empty = await minimize(record, async () => ({status:'mismatch'}), render);
  assert.deepEqual(empty.record.statements, []);
  assert.equal(empty.record.a, '0');
  assert.equal(empty.record.b, '0');
  await assert.rejects(minimize(record, async () => ({status:'agree'}), render), /reproduced/);
});
