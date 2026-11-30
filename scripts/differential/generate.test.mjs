import {test} from 'node:test';
import assert from 'node:assert/strict';
import {generate, seeded, minimize, smallerIntegers} from './generate.mjs';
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

test('integer reductions strictly decrease magnitude and terminate at zero', () => {
  assert.deepEqual(smallerIntegers('0'), []);
  assert.deepEqual(smallerIntegers('-8'), ['0', '-1', '-4']);
  assert.deepEqual(smallerIntegers('1'), ['0']);
});
test('reducer reaches a joint fixed point without accepting blocked candidates', async () => {
  const record = render({family:'arithmetic', type:'uint8', width:8, signed:false,
    unchecked:false, a:'128', b:'4', statements:['a = a + b;', 'a = a << uint256(128);', 'a = ~a;']});
  const oracle = async r => ({status: r.statements.includes('a = ~a;') ? 'blocked' :
    r.statements.some(s => s.includes('<<')) && BigInt(r.a) > 0n ? 'mismatch' : 'agree'});
  await assert.rejects(minimize(record, oracle), /confirmed mismatch/);
  const start = render({...record, statements:record.statements.slice(0, 2)});
  const reduced = await minimize(start, oracle);
  assert.equal(reduced.record.a, '1');
  assert.equal(reduced.record.b, '0');
  assert.deepEqual(reduced.record.statements, ['a = a << uint256(0);']);
  assert.equal(reduced.record.program, render(reduced.record).program);
  const again = await minimize(reduced.record, oracle);
  assert.deepEqual(again.record, reduced.record);
});
test('reducer propagates oracle failures instead of claiming minimality', async () => {
  const [record] = generate(1, 1);
  let calls = 0;
  await assert.rejects(minimize(record, async () => {
    if (++calls > 1) throw Error('provider disconnected');
    return {status:'mismatch'};
  }), /provider disconnected/);
});

test('blocked reductions are rejected and literals can enable later deletion', async () => {
  const start = render({family:'arithmetic', type:'uint8', width:8, signed:false,
    unchecked:false, a:'8', b:'0', statements:['a = a + b;']});
  let blocked = 0;
  const result = await minimize(start, async r => {
    if (r.a === '0') { blocked++; return {status:'blocked'}; }
    return {status:r.statements.length || r.a === '1' ? 'mismatch' : 'agree'};
  });
  assert.ok(blocked > 0);
  assert.equal(result.record.a, '1');
  assert.deepEqual(result.record.statements, []);
});
