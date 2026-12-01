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

test('integer reductions strictly decrease magnitude and terminate at zero', () => {
  assert.deepEqual(literalReductions('0'), []);
  assert.deepEqual(literalReductions('-8'), ['0', '1', '-1', '-4']);
  assert.deepEqual(literalReductions('1'), ['0']);
});
test('reducer reaches a joint fixed point without accepting blocked candidates', async () => {
  const record = render({family:'arithmetic', type:'uint8', width:8, signed:false,
    unchecked:false, a:'128', b:'4', statements:['a = a + b;', 'a = a << uint256(128);', 'a = ~a;']});
  const oracle = async r => ({status: r.statements.includes('a = ~a;') ? 'blocked' :
    r.statements.some(s => s.includes('<<')) && BigInt(r.a) > 0n ? 'mismatch' : 'agree'});
  await assert.rejects(minimize(record, oracle, render), /reproduced mismatch/);
  const start = render({...record, statements:record.statements.slice(0, 2)});
  const reduced = await minimize(start, oracle, render);
  assert.equal(reduced.complete, true);
  assert.equal(reduced.record.a, '1');
  assert.equal(reduced.record.b, '0');
  assert.deepEqual(reduced.record.statements, ['a = a << uint256(0);']);
  assert.equal(reduced.record.program, render(reduced.record).program);
  const again = await minimize(reduced.record, oracle, render);
  assert.deepEqual(again.record, reduced.record);
});
test('reducer propagates oracle failures instead of claiming minimality', async () => {
  const [record] = generate(1, 1);
  let calls = 0;
  await assert.rejects(minimize(record, async () => {
    if (++calls > 1) throw Error('provider disconnected');
    return {status:'mismatch'};
  }, render), /provider disconnected/);
});

test('blocked reductions are rejected and literals can enable later deletion', async () => {
  const start = render({family:'arithmetic', type:'uint8', width:8, signed:false,
    unchecked:false, a:'8', b:'0', statements:['a = a + b;']});
  let blocked = 0;
  const result = await minimize(start, async r => {
    if (r.a === '0') { blocked++; return {status:'blocked'}; }
    return {status:r.statements.length || r.a === '1' ? 'mismatch' : 'agree'};
  }, render);
  assert.ok(blocked > 0);
  assert.equal(result.complete, false);
  assert.equal(result.record.a, '1');
  assert.deepEqual(result.record.statements, []);
});

function adapterSpecimen() { return render({family:"arithmetic",type:"uint8",width:8,signed:false,unchecked:false,a:"255",b:"1",statements:["a = a + b;"]}); }

import {prepareFuzz, referenceFuzz, leanFuzzObservation, compareFuzz, fuzzOptions, finding, findingVerdict} from './run.mjs';
import {compiler} from '../evm-reference/generated.mjs';
import {referenceCompiler} from '../test-compiler.mjs';
test('fuzz options admit campaign size and reject malformed flags', () => {
  const args = ['--fuzz','1126','20000','--compiler','compiler.js','--out','/tmp/campaign'];
  assert.equal(fuzzOptions(args).count, 20000);
  assert.equal(fuzzOptions(args).family, 'arithmetic');
  for (const tail of [['--family','unknown'],['--size','0'],['--out'],['--compiler','again']])
    assert.throws(() => fuzzOptions([...args,...tail]));
  assert.throws(() => fuzzOptions(['--fuzz','NaN','10',...args.slice(3)]));
});
test('Lean adapter retains exact returned words and panic bytes, rejecting incomplete outcomes', () => {
  const row = {status:'broken',reason:'runtime expectation mismatch: run()',
    observed:[{signature:'run()',failed:false,values:['255'],revertBytes:[],returnBytes:[]}]};
  const actual = leanFuzzObservation(row);
  assert.equal(actual.returnData, '0x'+(255n).toString(16).padStart(64,'0'));
  assert.equal(compareFuzz(actual,{...actual}).status, 'agree');
  assert.equal(compareFuzz(actual,{...actual,returnData:'0x'}).status, 'mismatch');
  assert.equal(leanFuzzObservation({...row,status:'blocked'}).status, 'blocked');
  assert.equal(leanFuzzObservation({...row,reason:'import failed'}).status, 'blocked');
  assert.equal(leanFuzzObservation({...row,observed:[]}).status, 'blocked');
  const failed = leanFuzzObservation({...row,observed:[{...row.observed[0],failed:true,values:[],revertBytes:[78,72,123,113,17]}]});
  assert.equal(failed.returnData,'0x4e487b7111');
  assert.equal(compareFuzz(failed,{...failed,returnData:'0x4e487b7112'}).status,'mismatch');
  assert.equal(compareFuzz(actual,{status:'blocked'}).status,'blocked');
});
test('findings use stable content names and expose known, fixed and changed outcomes', () => {
  const lean = {status:'observed',failed:false,returnData:'0x01'}, reference = {...lean,returnData:'0x02'};
  const result = compareFuzz(lean,reference), fixture = finding(adapterSpecimen(),result,'local minimality');
  assert.equal(finding(adapterSpecimen(),result,'another note').name,fixture.name);
  assert.equal(findingVerdict(fixture.data,result),'known-mismatch');
  assert.equal(findingVerdict({...fixture.data,lean:{returnData:lean.returnData,status:lean.status,failed:lean.failed}},result),'known-mismatch');
  assert.equal(findingVerdict(fixture.data,compareFuzz(lean,lean)),'fixed');
  assert.equal(findingVerdict(fixture.data,compareFuzz(lean,{...reference,returnData:'0x03'})),'changed-mismatch');
  assert.equal(findingVerdict(fixture.data,{status:'blocked'}),'blocked');
});
test('new adapter reuses pinned compiler and EVM for scalar success and exact panic payload', async () => {
  const compile = compiler(referenceCompiler());
  const base = {...adapterSpecimen(),a:'1',b:'2',statements:['a = a + b;']};
  const prepared = prepareFuzz(render(base),compile);
  assert.equal(prepared.status,'ready');
  assert.deepEqual(prepared.fixture.header.settings.outputSelection,{'*':{'':['ast']}});
  assert.equal((await referenceFuzz(prepared)).returnData,'0x'+(3n).toString(16).padStart(64,'0'));
  const overflow = prepareFuzz(render({...base,a:'255'}),compile);
  const failed = await referenceFuzz(overflow);
  assert.equal(failed.failed,true);
  assert.equal(failed.returnData,'0x4e487b71'+(17n).toString(16).padStart(64,'0'));
  const invalid = prepareFuzz({...render(base),program:'contract Generated { nonsense }'},compile);
  assert.equal(invalid.status,'invalid');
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
