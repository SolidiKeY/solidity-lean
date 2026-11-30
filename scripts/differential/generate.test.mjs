import {test} from 'node:test';
import assert from 'node:assert/strict';
import {generate, seeded, minimize} from './generate.mjs';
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

test('minimization reaches a statement/literal fixed point and keeps observations', async () => {
  const record = render({...generate(1, 1).next().value, a:'128', b:'128',
    statements:['a = a + b;', 'a = a << uint256(128);', 'a = ~a;']});
  const observe = async r => ({status:r.statements.some(s => s.includes('<<')) && BigInt(r.a) >= 3n &&
    /uint256\([1-9]/.test(r.program) ? 'mismatch' : 'agree', program:r.program});
  const result = await minimize(record, observe);
  assert.deepEqual(result.record.statements, ['a = a << uint256(1);']);
  assert.equal(result.record.a, '4');
  assert.equal(result.record.b, '0');
  assert.equal(result.observation.program, result.record.program);
  const again = await minimize(result.record, observe);
  assert.equal(again.record.program, result.record.program);
});
test('minimization rejects blocked candidates and can delete an entire body', async () => {
  const record = generate(2, 1).next().value;
  const blocked = await minimize(record, async r => ({status:r.program === record.program ? 'mismatch' : 'blocked'}));
  assert.equal(blocked.record.program, record.program);
  const empty = await minimize(record, async () => ({status:'mismatch'}));
  assert.deepEqual(empty.record.statements, []);
  assert.equal(empty.record.a, '0');
  assert.equal(empty.record.b, '0');
  await assert.rejects(minimize(record, async () => ({status:'agree'})), /non-mismatch/);
});
