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
    'map[uint256(0)] = uint8(0); nested[uint256(0)][uint256(0)] = map[uint256(0)];'
  ];
  for (const [operation, statement] of expected.entries()) {
    const rng = {int: n => n === 18 ? operation : 0, uint32: () => 0};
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
