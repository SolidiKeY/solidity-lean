import test from 'node:test';
import assert from 'node:assert/strict';
import {generate, render} from './control.mjs';
import {seeded} from '../generate.mjs';
import {minimize} from '../generate.mjs';
test('control generation is deterministic, bounded and covers control forms', () => {
  const a = seeded(1204), b = seeded(1204), seen = [];
  for (let i=0; i<500; i++) {
    const record = generate(a, 8);
    assert.deepEqual(record, generate(b, 8));
    assert.equal(record.statements.length, 8);
    assert.equal(record.function, 'run()');
    seen.push(...record.statements);
  }
  for (const form of ['if (', 'for (', 'while (', 'do {', 'continue;', 'break;', 'helper(', 'require(', 'assert(', 'revert(', 'revert Control(', 'return a + ticks;', 'try this.probe'])
    assert.ok(seen.some(s => s.includes(form)), form);
  for (const size of [0,33,1.5,NaN]) assert.throws(() => generate(a,size));
});
test('control renderer retains helpers and modifier under statement deletion', async () => {
  const record=generate(seeded(8),4);
  const reduced=await minimize(record, async () => ({status:'mismatch'}), render);
  assert.equal(reduced.record.statements.length,0);
  assert.match(reduced.record.program,/function probe/);
  assert.equal(reduced.record.modifier,record.modifier);
});
