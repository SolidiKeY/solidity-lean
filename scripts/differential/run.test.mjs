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
