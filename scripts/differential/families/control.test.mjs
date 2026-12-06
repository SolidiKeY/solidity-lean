import test from 'node:test';
import assert from 'node:assert/strict';
import {generate, render, controlOptions, outputDirectory} from './control.mjs';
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

test('family-local CLI accepts control and rejects wrong or duplicate families', async () => {
  const args=['--fuzz','1204','20000','--family','control','--compiler','/tmp/compiler.js','--out','/tmp/campaign'];
  const opts=await controlOptions(args);
  assert.equal(opts.family,'control'); assert.equal(opts.count,20000);
  await assert.rejects(controlOptions(args.map(x => x === 'control' ? 'storage' : x)));
  await assert.rejects(controlOptions([...args,'--family','control']));
});


test('campaign output rejects symlink routes into the checkout', async () => {
  const {mkdtempSync, mkdirSync, symlinkSync, rmSync, realpathSync} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const {join} = await import('node:path');
  const temp = mkdtempSync(join(tmpdir(), 'control-output-'));
  try {
    const root = join(temp, 'checkout');
    mkdirSync(root);
    symlinkSync(root, join(temp, 'alias'), 'dir');
    assert.throws(() => outputDirectory(join(root, 'logs'), root), /outside checkout/);
    assert.throws(() => outputDirectory(join(temp, 'alias', 'logs'), root), /outside checkout/);
    assert.throws(() => outputDirectory(root, root), /outside checkout/);
    assert.equal(outputDirectory(join(temp, 'checkout-logs'), root),
      join(realpathSync(temp), 'checkout-logs'));
  } finally { rmSync(temp, {recursive:true, force:true}); }
});
