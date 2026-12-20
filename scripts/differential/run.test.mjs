// Guards against vacuous agreement and silently dropped refusal/mode denominators.
import test from 'node:test';
import assert from 'node:assert/strict';
import {validateRecords,summarize,coverage} from './run.mjs';
import {compare,variants} from '../evm-reference/generated.mjs';
const word = n => BigInt(n).toString(16).padStart(64,'0');
const record = {schema:1,index:0,seed:1108,kind:0,a:'0',b:'1',
  source:'contract Generated {}',expected:{failed:false,storage:['x = 0','y = 1'],revertData:'0x'}};
const actual = () => ({run:{failed:false,returnData:'0x'+word(0)+word(1)},
  storage:{failed:false,returnData:'0x'+word(0)+word(1)},rawStorage:['0','1']});
test('all modelled fields detect mutations including post-revert storage',()=>{
  assert.equal(compare(record,actual()),true);
  for (const mutate of [a=>{a.run.failed=true;},a=>{a.run.returnData='0x';},
    a=>{a.storage.failed=true;},a=>{a.storage.returnData='0x';},a=>{a.rawStorage[0]='2';}]) {
    const a=actual();mutate(a);assert.equal(compare(record,a),false);
  }
  const reverted={...record,expected:{...record.expected,failed:true,revertData:'0x'}};
  const a=actual();a.run={failed:true,returnData:'0x',exception:'revert'};
  assert.equal(compare(reverted,a),true);
  a.rawStorage[0]='7';assert.equal(compare(reverted,a),false);
  a.rawStorage[0]='0';a.run.exception='out of gas';assert.equal(compare(reverted,a),false);
});
test('panic payload bytes are compared exactly',()=>{
  const panic='0x4e487b71'+word(0x11);
  const r={...record,expected:{...record.expected,failed:true,revertData:panic}};
  const a=actual();a.run={failed:true,exception:'revert',returnData:panic};
  assert.equal(compare(r,a),true);
  a.run.returnData='0x4e487b71'+word(0x12);assert.equal(compare(r,a),false);
});
test('missing, duplicate and empty matrices cannot pass',()=>{
  const row={record,variants:variants.map(variant=>({variant,status:'agree'}))};
  assert.equal(summarize([row],1).modes['legacy-off'].agree,1);
  assert.throws(()=>summarize([],0));
  assert.throws(()=>summarize([row],2));
  assert.throws(()=>summarize([{...row,variants:row.variants.slice(1)}],1));
  assert.throws(()=>summarize([{...row,variants:row.variants.map(()=>row.variants[0])}],1));
});
test('refusals remain visible and malformed generator output is rejected',()=>{
  validateRecords([record],1,1108);
  assert.throws(()=>validateRecords([],1,1108));
  assert.throws(()=>validateRecords([{...record,index:1}],1,1108));
  assert.throws(()=>validateRecords([{...record,a:'-1'}],1,1108));
  const refusal={index:0,seed:1108,refusal:'unsupported statement'};
  validateRecords([refusal],1,1108);
  const s=summarize([{record:refusal,variants:[]}],1);
  assert.equal(s.refused,1);assert.equal(s.admitted,0);
});

test('coverage separates both operand boundaries and outcomes by family',()=>{
  const f=coverage([record,{...record,index:1,expected:{...record.expected,failed:true}}]);
  assert.deepEqual(f[0],{total:2,success:1,failure:1,aBoundary:2,bBoundary:2});
  assert.equal(f[1].total,0);
});

import {generate, familyExports} from './generate.mjs';
import {evaluateFuzzBatch, fuzzOptions, finding, findingVerdict, validateFinding, replayFindings} from './run.mjs';
test('CLI selects all registered families and rejects prototype names', () => {
  const args = ['--fuzz','1206','4','--compiler','compiler.js','--out','/tmp/shared-control'];
  for (const family of ['arithmetic','storage','control','abi'])
    assert.equal(fuzzOptions([...args,'--family',family]).family,family);
  for (const family of ['constructor','__proto__','toString','other'])
    assert.throws(() => fuzzOptions([...args,'--family',family]),/unknown family/);
});
test('shared execution preserves mixed input order and invalid versus blocked', async () => {
  const names = ['abi','storage','control','arithmetic'];
  const records = names.map(family => generate(1206,1,{family}).next().value);
  const seen = [];
  const compile = input => { seen.push(input.sources['generated.sol'].content); return {errors:[{severity:'error'}]}; };
  const bad = {...records[0],function:'other()'};
  const results = await evaluateFuzzBatch([records[0],bad,...records.slice(1),{...records[0],family:'toString'}],compile,'/unused');
  assert.deepEqual(results.map(r => r.status),['invalid','blocked','invalid','invalid','invalid','blocked']);
  assert.deepEqual(seen,records.map(r => r.program));
  assert.equal(typeof familyExports('control').evaluateBatch,'function');
  assert.equal(typeof familyExports('abi').evaluateBatch,'function');
  assert.deepEqual((await evaluateFuzzBatch(records,() => {throw Error('must not compile');},'/unused',0)).map(r => r.status),names.map(() => 'blocked'));
});
const mismatch = () => ({status:'mismatch',lean:{status:'observed',failed:true,returnData:'0x00'},
  reference:{status:'observed',failed:true,returnData:'0x01'}});
test('all family replay schemas retain exact observations and reject invalid identities', () => {
  for (const family of ['arithmetic','storage','control','abi']) {
    const record = generate(1206,1,{family}).next().value;
    const saved = finding(record,mismatch(),'test only').data;
    assert.equal(validateFinding(saved),saved);
    for (const patch of [{family:'unknown'},{function:'other()'},{args:['1']},{program:null},
      {variant:{viaIR:true,optimizer:false}},{variant:{viaIR:false,optimizer:true}},
      {lean:{status:'blocked'}},{lean:{...saved.lean,returnData:'0x0'}},
      {lean:{...saved.lean,returnData:'0xzz'}},{lean:saved.reference}])
      assert.throws(() => validateFinding({...saved,...patch}));
    assert.equal(findingVerdict(saved,mismatch()),'known-mismatch');
    assert.equal(findingVerdict(saved,{...mismatch(),reference:{...saved.reference,returnData:'0x0100'}}),'changed-mismatch');
    assert.equal(findingVerdict(saved,{...mismatch(),lean:{...saved.lean,failed:false}}),'changed-mismatch');
    for (const status of ['invalid','blocked']) assert.equal(findingVerdict(saved,{status}),'blocked');
  }
});
test('tracked replay selects the requested family without treating rejected compilation as recurrence', async () => {
  const seen = [];
  const compile = input => {seen.push(input.sources['generated.sol'].content); return {errors:[{severity:'error'}]};};
  for (const family of ['arithmetic','storage','control','abi']) {
    seen.length = 0;
    const rows = await replayFindings(compile,'/unused',{family});
    assert.ok(rows.every(r => r.saved.family === family && r.status === 'blocked' && r.actual.status === 'invalid'));
    assert.deepEqual(seen,rows.map(r => r.saved.program));
    if (family === 'arithmetic' || family === 'control') assert.ok(rows.length > 0);
  }
  await assert.rejects(replayFindings(compile,'/unused',{family:'toString'}),/unknown family/);
});

import {mkdtempSync, symlinkSync, rmSync, existsSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {resolve} from 'node:path';
import {fuzzMain} from './run.mjs';
test('shared campaigns reject symlinked evidence paths before compiler or output writes', async () => {
  const dir = mkdtempSync(resolve(tmpdir(),'shared-output-'));
  try {
    symlinkSync(resolve(import.meta.dirname,'../..'),resolve(dir,'checkout'));
    const out = resolve(dir,'checkout','must-not-create-shared-evidence');
    await assert.rejects(fuzzMain(['--fuzz','1','1','--family','control',
      '--compiler','does-not-exist.js','--out',out]),/output must be outside checkout/);
    assert.equal(existsSync(out),false);
  } finally { rmSync(dir,{recursive:true,force:true}); }
});

import {writeFileSync} from 'node:fs';
import {validateExistingFinding} from './run.mjs';
test('existing findings reject changed source, call, family, variant and either observation', () => {
  const dir = mkdtempSync(resolve(tmpdir(),'shared-finding-'));
  try {
    for (const family of ['arithmetic','storage','control','abi']) {
      const record = generate(1206,1,{family}).next().value;
      const saved = finding(record,mismatch(),'test only').data;
      const path = resolve(dir,family+'.json');
      writeFileSync(path,JSON.stringify(saved));
      validateExistingFinding(path,saved);
      for (const patch of [{program:saved.program+'\n'},{function:'other()'},
        {args:['0']},{family:'other'},{variant:{viaIR:true,optimizer:false}},
        {variant:{viaIR:false,optimizer:true}},
        {lean:{...saved.lean,returnData:'0x0000'}},
        {reference:{...saved.reference,returnData:'0x0100'}},
        {lean:{...saved.lean,failed:false}}]) {
        assert.throws(() => validateExistingFinding(path,{...saved,...patch}),/existing finding differs/);
      }
      const link = resolve(dir,family+'-link.json'); symlinkSync(path,link);
      assert.throws(() => validateExistingFinding(link,saved),/regular file/);
    }
  } finally { rmSync(dir,{recursive:true,force:true}); }
});

// Opt in with DF2_SOLC (pinned soljson) after building Solidity.Tools.Upstream and
// Solidity.Tools.DifferentialObservationV2: one batch, both sides, one deployment each.
import {stateSequenceBatch, replayStateSequenceBatch} from './run.mjs';
import {ReplayIdentityError} from './state-observation.mjs';
test('real state sequences: agree, unadmitted, rejected, and replay by identity',
  {skip:!process.env.DF2_SOLC, timeout:900000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const agree = {program:'pragma solidity 0.8.38; contract Generated { uint8 a; int16 b; mapping(uint256 => uint8) m;' +
      ' uint8[] xs; function set() external { a = 7; b = -2; m[5] = 9; xs.push(3); }' +
      ' function bad() external { a = 99; require(false); }' +
      ' function run() external view returns (uint256) { return a; } }', calls:['set()', 'bad()', 'run()']};
    const outside = {program:'pragma solidity 0.8.38; contract Generated { bytes32 h;' +
      ' function run() external returns (uint256) { h = bytes32(uint256(1)); return 1; } }', calls:['run()']};
    const rejected = {program:'pragma solidity 0.8.38; contract Generated { function run() external { x; } }', calls:['run()']};
    const internal = {program:'pragma solidity 0.8.38; contract Generated { function run() internal {} }', calls:['run()']};
    const dynamic = {program:'pragma solidity 0.8.38; contract Generated {' +
      ' function run() external pure returns (uint256[] memory r) { r = new uint256[](1); } }', calls:['run()']};
    const work = mkdtempSync(resolve(tmpdir(), 'state-run-'));
    try {
      const batch = [agree, outside, rejected, {program:'x', calls:['run(uint256)']}, internal, dynamic];
      const results = await stateSequenceBatch(batch, compile, work);
      const [a, o, r, m, n, d] = results;
      assert.equal(a.status, 'agree', JSON.stringify(a.comparison ?? a));
      assert.deepEqual([a.comparison.credited, a.comparison.steps.map(s => s.verdict)], [4, ['agree', 'agree', 'agree', 'agree']]);
      assert.deepEqual([a.components.compiler.version, Object.keys(a.components.observation.lean)],
        ['0.8.38+commit.1835d247', ['toolchain', 'tree', 'uncommitted']]);
      assert.deepEqual([o.status, o.subset.outside.map(x => x.label)], ['invalid', ['bytes32']]);
      assert.equal(r.status, 'invalid');
      assert.deepEqual([m.status, /unsupported state sequence/.test(m.reason)], ['blocked', true]);
      assert.deepEqual([n.status, n.reason], ['invalid', 'call without an external selector']);
      assert.deepEqual([d.status, /static returns only/.test(d.reason)], ['invalid', true]);
      const replayed = await replayStateSequenceBatch(results, batch, compile, work);
      assert.deepEqual(replayed.map(x => x.status), ['replayed', ...Array(5).fill('unsealed')]);
      // Only records that reach Lean enter the manifest: with a second one, the first
      // replayed alone is another identity.
      const pair = [agree, {...agree, calls:['set()']}];
      const both = await stateSequenceBatch(pair, compile, work);
      assert.deepEqual(both.map(x => x.status), ['agree', 'agree']);
      assert.equal((await replayStateSequenceBatch([both[0]], [agree], compile, work).catch(e => e)).changed?.join(),
        'fixture', 'a record replayed outside its batch is another identity');
      const alone = await stateSequenceBatch([agree], compile, work);
      const [same] = await replayStateSequenceBatch(alone, [agree], compile, work);
      assert.equal(same.status, 'replayed');
      const [flip] = await replayStateSequenceBatch([{...alone[0], status:'mismatch'}], [agree], compile, work);
      assert.equal(flip.status, 'nondeterministic');
      await assert.rejects(replayStateSequenceBatch(alone, [{...agree, program:agree.program + ' '}], compile, work),
        e => e instanceof ReplayIdentityError && e.changed.join() === 'fixture,source');
      await assert.rejects(replayStateSequenceBatch(alone, [{...agree, calls:['set()', 'run()', 'bad()']}], compile, work),
        e => e instanceof ReplayIdentityError && e.changed.includes('calls'));
      await assert.rejects(replayStateSequenceBatch([{status:'agree'}], [agree], compile, work), ReplayIdentityError);
      const [gone] = await replayStateSequenceBatch(alone, [outside], compile, work);
      assert.equal(gone.status, 'unreplayable');
    } finally { rmSync(work, {recursive:true, force:true}); }
  });
