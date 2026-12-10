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
  assert.deepEqual(literalReductions('-1'), ['0', '1']);
  assert.deepEqual(literalReductions('-8'), ['0', '1', '-1', '-4', '8']);
  assert.deepEqual(literalReductions('12'), ['0', '1', '-1', '6', '8']);
});

test('integer reductions strictly decrease magnitude and terminate at zero', () => {
  assert.deepEqual(literalReductions('0'), []);
  assert.deepEqual(literalReductions('-8'), ['0', '1', '-1', '-4', '8']);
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

import {narrowings} from './families/arithmetic.mjs';
test('shrinking finds a power-of-two threshold, drops sign and unchecked, and narrows the type', async () => {
  const record = render({family:'arithmetic', type:'int184', width:184, signed:true, unchecked:true,
    a:'-628760231095862624931747039700223571999', b:'77',
    statements:['a = a ** uint8(2);', 'a = int184(uint184(a));', 'a = (a < b) ? int184(1) : int184(0);']});
  let calls = 0;
  const oracle = async r => { calls++;
    const m = BigInt(r.a) < 0n ? -BigInt(r.a) : BigInt(r.a);
    if (m >= 1n << BigInt(r.width - 1)) return {status:'invalid'};
    return {status:r.statements.some(s => s.includes('** uint8(2)')) && m >= 1n << 128n ? 'mismatch' : 'agree'}; };
  const reduced = await minimize(record, oracle, render, {narrowings});
  assert.equal(reduced.complete, true);
  assert.equal(reduced.record.a, String(1n << 128n));
  assert.equal(reduced.record.b, '0');
  assert.equal(reduced.record.unchecked, false);
  assert.equal(reduced.record.type, 'int136');
  assert.deepEqual(reduced.record.statements, ['a = a ** uint8(2);']);
  assert.equal(reduced.record.program, render(reduced.record).program);
  assert.ok(calls < 120, `oracle calls: ${calls}`);
  assert.deepEqual((await minimize(reduced.record, oracle, render, {narrowings})).record, reduced.record);
});
test('narrowing retypes the operand casts only, smallest width first', () => {
  const spec = render({family:'arithmetic', type:'uint24', width:24, signed:false, unchecked:false, a:'1', b:'2',
    statements:['a = a << uint24(3);', 'a = uint24(int24(a));', 'a = (a == b) ? uint24(1) : uint24(0);', 'a = uint24(uint64(a));']});
  const [first, second, ...rest] = narrowings(spec);
  assert.equal(rest.length, 0);
  assert.equal(first.type, 'uint8'); assert.equal(second.width, 16);
  assert.deepEqual(first.statements, ['a = a << uint24(3);', 'a = uint8(int8(a));', 'a = (a == b) ? uint8(1) : uint8(0);', 'a = uint8(uint64(a));']);
  assert.match(render(second).program, /returns \(uint16\) \{ uint16 a = uint16\(1\);/);
});

test('arithmetic statements cover operand, assignment, shift, exponent, cast and scope forms', () => {
  const statements = [...generate(1204, 4000)].flatMap(r => r.statements.map(s => [r, s]));
  const some = (pattern, when = () => true) => assert.ok(statements.some(([r, s]) => when(r) && pattern.test(s)), String(pattern));
  for (const pattern of [/^b = /, /^(\+\+|--)[ab];$/, /^[ab](\+\+|--);$/, /^a (\+|-|\*|\/|%|<<|>>|&|\||\^)= /,
    /= b (-|\/|%) a;$/, /= a \* a;$/, /= u?int\d+\(-?\d+\) (\/|%) [ab];$/, /(<<|>>) uint256\(\d+\);$/,
    /(<<|>>) uint8\(\d+\);$/, /\*\* uint8\([0-8]\);$/, /\? [ab] : [ab];$/, /\? u?int\d+\(1\) : u?int\d+\(0\);$/,
    /= ~/, /= u?int\d+\(u?int\d+\(u?int\d+\(u?int\d+\(/]) some(pattern);
  some(/(<<|>>) [ab];$/, r => !r.signed); some(/\*\* uint8\([ab]\);$/, r => !r.signed);
  some(/(<<|>>) uint\d+\([ab]\);$/, r => r.signed); some(/\*\* uint8\(uint\d+\([ab]\)\);$/, r => r.signed);
  some(/= -/, r => r.signed); some(/^unchecked \{ .* \}$/, r => !r.unchecked);
  // Unsigned negation and nested unchecked blocks are compile errors.
  assert.ok(!statements.some(([r, s]) => (!r.signed && /= -[ab(]|= -u?int/.test(s)) || (r.unchecked && s.startsWith('unchecked'))));
  for (const edge of ['/ b', '% b']) assert.ok([...generate(1204, 4000)].some(r => r.b === '0' && r.statements.some(s => s.includes(edge))));
});

test('shrinking reduces each literal of a statement in place and unwraps single unchecked statements', async () => {
  const record = render({family:'arithmetic', type:'int16', width:16, signed:true, unchecked:false, a:'5', b:'9',
    statements:['unchecked { a = int16(uint16(uint8(int8(int16(-77))))) + int16(300); }', 'b = int16(40) << uint8(200);']});
  const numbers = r => r.statements.flatMap(s => [...s.matchAll(/\((-?\d+)\)/g)].map(m => BigInt(m[1])));
  const oracle = async r => { const n = numbers(r);
    return {status:n.length === 4 && n[0] <= -64n && n[1] >= 256n && n[2] === 40n && n[3] >= 128n ? 'mismatch' : 'agree'}; };
  const reduced = await minimize(record, oracle, render);
  assert.deepEqual(reduced.record.statements, ['a = int16(uint16(uint8(int8(int16(-64))))) + int16(256);', 'b = int16(40) << uint8(128);']);
  assert.equal(reduced.complete, true);
  assert.doesNotMatch(reduced.minimality, /narrower/);
  assert.match((await minimize(record, oracle, render, {narrowings})).minimality, /narrower operand types/);
});
test('a blocked candidate in an early pass does not taint a clean final pass', async () => {
  let blocked = 0;
  const result = await minimize(specimen(), async r => r.statements.length === 2 && !blocked++ ? {status:'blocked'} :
    {status:r.statements.some(s => s.includes('<<')) ? 'mismatch' : 'agree'}, render);
  assert.equal(blocked > 0, true); assert.equal(result.complete, true);
});
test('narrowing keeps constant shift and exponent operands and retypes local ones', () => {
  const spec = render({family:'arithmetic', type:'int256', width:256, signed:true, unchecked:false, a:'1', b:'2',
    statements:['a <<= uint256(5);', 'b = a >> uint256(uint256(b));', 'a = b ** uint8(3);', 'a = a << uint256(b);', 'a = int256(7) >> uint8(9);']});
  assert.deepEqual(narrowings(spec)[0].statements,
    ['a <<= uint256(5);', 'b = a >> uint8(uint8(b));', 'a = b ** uint8(3);', 'a = a << uint8(b);', 'a = int8(7) >> uint8(9);']);
});

import {families, familyExports, renderFamily, minimizeFamily} from './generate.mjs';
import * as arithmeticFamily from './families/arithmetic.mjs';
import * as storageFamily from './families/storage.mjs';
import * as controlFamily from './families/control.mjs';
import * as abiFamily from './families/abi.mjs';
const registered = {arithmetic:arithmeticFamily, storage:storageFamily, control:controlFamily, abi:abiFamily};
test('shared registration preserves each existing generator and seeded stream', () => {
  assert.deepEqual(Object.keys(families), Object.keys(registered));
  assert.ok(Object.isFrozen(families));
  for (const [family, exports] of Object.entries(registered)) {
    assert.equal(familyExports(family), exports);
    assert.equal(families[family], exports.generate);
    const rng = seeded(1206);
    const expected = Array.from({length:24}, (_, index) => ({seed:1206,index,...exports.generate(rng,3)}));
    const records = [...generate(1206,24,{family})];
    assert.deepEqual(records, expected);
    assert.deepEqual(records, [...generate(1206,24,{family})]);
    assert.notDeepEqual(records, [...generate(1207,24,{family})]);
    for (const record of records) assert.deepEqual(renderFamily(record), record);
  }
  for (const family of ['constructor','toString','__proto__','missing']) {
    assert.throws(() => familyExports(family), /unknown family/);
    assert.throws(() => [...generate(1,1,{family})], /unknown family/);
  }
});
test('shared minimization uses family rendering and retains unresolved refusals', async () => {
  for (const family of Object.keys(registered)) {
    const [record] = generate(1206,1,{family,size:2});
    const evaluate = async candidate => {
      assert.equal(candidate.family, family);
      assert.equal(candidate.program, renderFamily(candidate).program);
      return {status:candidate.program === record.program ? 'mismatch' : 'blocked'};
    };
    const reduced = await minimizeFamily(record,evaluate);
    assert.equal(reduced.record.program,record.program);
    assert.equal(reduced.complete,false);
    await assert.rejects(minimizeFamily(record,async () => ({status:'invalid'})), /reproduced/);
  }
});
test('shared reducers retain arithmetic narrowing and ABI payload reductions', async () => {
  const arithmetic = await minimizeFamily(specimen(),async () => ({status:'mismatch'}));
  assert.match(arithmetic.minimality,/narrower operand types/);
  const record = abiFamily.render({family:'abi',kind:'encode',declarations:[],
    statements:['bytes memory payload = hex"aabbccdd";'],expression:'keccak256(payload)'});
  const reduced = await minimizeFamily(record,async r => ({status:r.statements.length ? 'mismatch' : 'invalid'}));
  assert.deepEqual(reduced.record.statements,['bytes memory payload = hex"";']);
  assert.equal(reduced.complete,true);
  assert.match(reduced.minimality,/ABI byte and string/);
  assert.equal((await minimizeFamily(reduced.record,async r => ({status:r.statements.length ? 'mismatch' : 'invalid'}))).record.program,reduced.record.program);
});
