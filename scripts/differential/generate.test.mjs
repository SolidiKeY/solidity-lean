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

test('shrinker removes statements and reduces all literal sites to a fixed point', async () => {
  const {shrinkProgram} = await import('./generate.mjs');
  const record = render({family:'arithmetic',type:'uint8',width:8,signed:false,
    unchecked:false,a:'200',b:'99',statements:['a = a + b;', 'a = a << uint256(16);', 'a = ~a;']});
  const observe = async r => ({status:r.statements.some(s => /uint256\([1-9]/.test(s)) && BigInt(r.a) >= 2n ? 'mismatch' : 'agree'});
  const result = await shrinkProgram(record, observe);
  assert.equal(result.record.a, '2');
  assert.equal(result.record.b, '0');
  assert.deepEqual(result.record.statements, ['a = a << uint256(1);']);
  assert.equal((await shrinkProgram(result.record, observe)).record.program, result.record.program);
});
test('shrinker never accepts blocked observations as mismatch and rejects an agreeing start', async () => {
  const {shrinkProgram} = await import('./generate.mjs');
  const record = [...generate(7, 1)][0];
  const result = await shrinkProgram(record, async r => ({status:r.program === record.program ? 'mismatch' : 'blocked'}));
  assert.equal(result.record.program, record.program);
  await assert.rejects(shrinkProgram(record, async () => ({status:'agree'})), /bilateral/);
});
